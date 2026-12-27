/-!
# Ultra-fast pure-kernel GMP bitwise wheel sieve for `2x^5 + 3y^5 = 5z^5`

Uses the exact congruence `y ≡ z (mod 10)` (from mod 2 and mod 25) together with
`y^5 ≡ z^5 (mod 11)`, giving wheel modulus `M = 110` with ONLY 5 digits per `z`,
ZERO `combine` overhead, top-level precomputed prime tables and masks, and a
12-prime `skipZ` filter that eliminates ~36% of odd `z` in O(1).
-/

noncomputable section
set_option autoImplicit false

namespace GeneralizedBeal.Sieve235

/-- Wheel modulus `M = 10 * 11 = 110`. -/
def M : Nat := 110

/-- Padding for single shift `d = d10 + d11` (`max sieve prime = 271`, so `shift ≤ 270`). -/
def padStep : Nat := 270

/-- Bias `110 * 11000 = 1,210,000` so `270 ≤ t < 21,728` covers `|y| < 9 * 2^17 = 1,179,648`. -/
def bias : Nat := 1210000

/-- Base bitvector width covering `|y| ≤ 1,179,647` with `padStep = 270`. -/
def width : Nat := 21728

/-! ### Core bit primitives (explicit recursors for fast kernel reduction) -/

def unionBits (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec 0 (fun a s => Nat.lor (f a) s) n

def low (n : Nat) : Nat :=
  (Nat.shiftLeft 1 n).sub 1

def copiesMul (q n : Nat) : Nat :=
  (low (q * n)).div (low q)

/-! ### Fifth-power residue tables for `2x^5 + 3y^5 = 5z^5` -/

def dots (q : Nat) : Nat :=
  let d := unionBits q fun a =>
    let r := (2 * a ^ 5) % q
    Nat.shiftLeft 1 (r * q)
  Nat.lor d (Nat.shiftLeft d (q * q))

def table (q step b : Nat) : Nat :=
  unionBits q fun t =>
    let y := ((step.mul t).add (q.sub (b.mod q))).mod q
    let r := (3 * y ^ 5) % q
    let sh := ((q.sub r).mul q).sub t
    (dots q).shiftRight sh

def rowFrom (q tbl maskq z : Nat) : Nat :=
  let zm := z.mod q
  let z2 := (zm.mul zm).mod q
  let z4 := (z2.mul z2).mod q
  let z5 := ((5).mul ((z4.mul zm).mod q)).mod q
  (tbl.shiftRight (z5.mul q)).land maskq

def negInv (q : Nat) : Nat :=
  q.sub ((M.pow (q.sub 2)).mod q)

def shiftOf (q ninv d : Nat) : Nat :=
  (ninv.mul d).mod q

/-! ### Top-level precomputed constants (cached once per kernel batch) -/

def initMask : Nat := low width

def rep211 : Nat := copiesMul 211 (width / 211 + 1)
def tbl211 : Nat := table 211 M bias
def inv211 : Nat := negInv 211
def mk211  : Nat := low 211

def rep241 : Nat := copiesMul 241 (width / 241 + 1)
def tbl241 : Nat := table 241 M bias
def inv241 : Nat := negInv 241
def mk241  : Nat := low 241

def rep131 : Nat := copiesMul 131 (width / 131 + 1)
def tbl131 : Nat := table 131 M bias
def inv131 : Nat := negInv 131
def mk131  : Nat := low 131

def rep191 : Nat := copiesMul 191 (width / 191 + 1)
def tbl191 : Nat := table 191 M bias
def inv191 : Nat := negInv 191
def mk191  : Nat := low 191

def rep41  : Nat := copiesMul 41 (width / 41 + 1)
def tbl41  : Nat := table 41 M bias
def inv41  : Nat := negInv 41
def mk41   : Nat := low 41

def rep61  : Nat := copiesMul 61 (width / 61 + 1)
def tbl61  : Nat := table 61 M bias
def inv61  : Nat := negInv 61
def mk61   : Nat := low 61

def rep31  : Nat := copiesMul 31 (width / 31 + 1)
def tbl31  : Nat := table 31 M bias
def inv31  : Nat := negInv 31
def mk31   : Nat := low 31

def rep151 : Nat := copiesMul 151 (width / 151 + 1)
def tbl151 : Nat := table 151 M bias
def inv151 : Nat := negInv 151
def mk151  : Nat := low 151

def rep181 : Nat := copiesMul 181 (width / 181 + 1)
def tbl181 : Nat := table 181 M bias
def inv181 : Nat := negInv 181
def mk181  : Nat := low 181

def rep271 : Nat := copiesMul 271 (width / 271 + 1)
def tbl271 : Nat := table 271 M bias
def inv271 : Nat := negInv 271
def mk271  : Nat := low 271

def rep71  : Nat := copiesMul 71 (width / 71 + 1)
def tbl71  : Nat := table 71 M bias
def inv71  : Nat := negInv 71
def mk71   : Nat := low 71

def rep251 : Nat := copiesMul 251 (width / 251 + 1)
def tbl251 : Nat := table 251 M bias
def inv251 : Nat := negInv 251
def mk251  : Nat := low 251

/-! ### Fast modular skip and exact mod-11 digits -/

/-- Primes `p` (plus `5` via mod 25) that can never divide `z` in a primitive solution. -/
def skipZ (z : Nat) : Bool :=
  (z.mod 5).beq 0 || (z.mod 11).beq 0 || (z.mod 31).beq 0 || (z.mod 41).beq 0 ||
  (z.mod 101).beq 0 || (z.mod 131).beq 0 || (z.mod 151).beq 0 ||
  (z.mod 191).beq 0 || (z.mod 211).beq 0 || (z.mod 241).beq 0 ||
  (z.mod 251).beq 0 || (z.mod 271).beq 0

/-- Exact allowed `d11 = 10 * t11` values mod 11 (only 5 per `z`). -/
def choices11 (z : Nat) : List Nat :=
  match z.mod 11 with
  | 1 | 3 | 4 | 5 | 9 => [20, 60, 70, 80, 100]
  | 2 | 6 | 7 | 8 | 10 => [10, 30, 40, 50, 90]
  | _ => []

/-! ### Exact survival test -/

def bisect5 (d : Nat) : Nat → Nat → Nat :=
  Nat.rec
    (fun a => a)
    (fun b next a =>
      let m := a.add (Nat.shiftLeft 1 b)
      next (Bool.rec a m ((m.pow 5).ble d)))

def reject235 (z : Nat) (y : Int) : Bool :=
  let num := ((5 : Int) * (z : Int) ^ 5 - 3 * y ^ 5).natAbs
  (y == 0) || (z == 1 && y == 1) || (Nat.gcd z y.natAbs != 1) ||
  (num % 2 != 0) || (num == 0) ||
  let d := num / 2
  let a := bisect5 d 21 0
  (a ^ 5 < d && d < (a + 1) ^ 5)

def allBits (p : Nat → Bool) : Nat → Nat → Nat → Bool :=
  Nat.rec
    (fun start m => m.beq 0 || (m.beq 1 && p start))
    (fun b next start m =>
      let w := Nat.shiftLeft 1 b
      m.beq 0 ||
        (next start (m.land (low w)) &&
          next (start.add w) (m.shiftRight w)))

/-- Sift one combined digit `d = d10 + d11` using 8 pre-forced masks and 4 lazy fallback primes. -/
def checkDigit (z d b211 b241 b131 b191 b41 b61 b31 b151 : Nat) : Bool :=
  let m := initMask.land (b211.shiftLeft (shiftOf 211 inv211 d))
  let m := m.land (b241.shiftLeft (shiftOf 241 inv241 d))
  let m := m.land (b131.shiftLeft (shiftOf 131 inv131 d))
  let m := m.land (b191.shiftLeft (shiftOf 191 inv191 d))
  let m := m.land (b41.shiftLeft (shiftOf 41 inv41 d))
  let m := m.land (b61.shiftLeft (shiftOf 61 inv61 d))
  let m := m.land (b31.shiftLeft (shiftOf 31 inv31 d))
  let m := m.land (b151.shiftLeft (shiftOf 151 inv151 d))
  Bool.rec
    (let m := m.land ((rep181.mul (rowFrom 181 tbl181 mk181 z)).shiftLeft (shiftOf 181 inv181 d))
     Bool.rec
       (let m := m.land ((rep271.mul (rowFrom 271 tbl271 mk271 z)).shiftLeft (shiftOf 271 inv271 d))
        Bool.rec
          (let m := m.land ((rep71.mul (rowFrom 71 tbl71 mk71 z)).shiftLeft (shiftOf 71 inv71 d))
           Bool.rec
             (let m := m.land ((rep251.mul (rowFrom 251 tbl251 mk251 z)).shiftLeft (shiftOf 251 inv251 d))
              Bool.rec
                (allBits (fun t => reject235 z ((M : Int) * (t : Int) - (bias : Int) + (d : Int))) 15 0 m)
                true (m.beq 0))
             true (m.beq 0))
          true (m.beq 0))
       true (m.beq 0))
    true (m.beq 0)

/-- Check all `y` with `|y| < 9 * 2^17` for a single odd `z`. -/
def checkZ (z : Nat) : Bool :=
  Bool.rec
    (let d10  := (11).mul (z.mod 10)
     let b211 := rep211.mul (rowFrom 211 tbl211 mk211 z)
     let b241 := rep241.mul (rowFrom 241 tbl241 mk241 z)
     let b131 := rep131.mul (rowFrom 131 tbl131 mk131 z)
     let b191 := rep191.mul (rowFrom 191 tbl191 mk191 z)
     let b41  := rep41.mul  (rowFrom 41  tbl41  mk41  z)
     let b61  := rep61.mul  (rowFrom 61  tbl61  mk61  z)
     let b31  := rep31.mul  (rowFrom 31  tbl31  mk31  z)
     let b151 := rep151.mul (rowFrom 151 tbl151 mk151 z)
     Bool.rec
       ((choices11 z).all fun d11 =>
         checkDigit z (d10.add d11) b211 b241 b131 b191 b41 b61 b31 b151)
       true
       ((b211.beq 0) || (b241.beq 0) || (b131.beq 0) || (b191.beq 0) ||
        (b41.beq 0) || (b61.beq 0) || (b31.beq 0) || (b151.beq 0)))
    true (skipZ z)

/-- Check a contiguous range of `n` odd values `z = 2*(lo + i) + 1`, `0 ≤ i < n`. -/
def checkBatch (lo n : Nat) : Bool :=
  Nat.rec true (fun i acc => acc && checkZ (2 * (lo + i) + 1)) n

end GeneralizedBeal.Sieve235

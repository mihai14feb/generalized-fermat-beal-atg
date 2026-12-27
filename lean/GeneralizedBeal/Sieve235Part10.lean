import GeneralizedBeal.Sieve235Combine

/-! Kernel certificate for the odd `z = 2k + 1` with `327680 ≤ k < 360448`. -/

set_option autoImplicit false
set_option maxHeartbeats 0

namespace GeneralizedBeal.Sieve235.Part10

open GeneralizedBeal.Sieve235

theorem b00 : checkBatch (32768 * 10 + 1024 * 0) 1024 = true := by
  decide +kernel

theorem b01 : checkBatch (32768 * 10 + 1024 * 1) 1024 = true := by
  decide +kernel

theorem b02 : checkBatch (32768 * 10 + 1024 * 2) 1024 = true := by
  decide +kernel

theorem b03 : checkBatch (32768 * 10 + 1024 * 3) 1024 = true := by
  decide +kernel

theorem b04 : checkBatch (32768 * 10 + 1024 * 4) 1024 = true := by
  decide +kernel

theorem b05 : checkBatch (32768 * 10 + 1024 * 5) 1024 = true := by
  decide +kernel

theorem b06 : checkBatch (32768 * 10 + 1024 * 6) 1024 = true := by
  decide +kernel

theorem b07 : checkBatch (32768 * 10 + 1024 * 7) 1024 = true := by
  decide +kernel

theorem b08 : checkBatch (32768 * 10 + 1024 * 8) 1024 = true := by
  decide +kernel

theorem b09 : checkBatch (32768 * 10 + 1024 * 9) 1024 = true := by
  decide +kernel

theorem b10 : checkBatch (32768 * 10 + 1024 * 10) 1024 = true := by
  decide +kernel

theorem b11 : checkBatch (32768 * 10 + 1024 * 11) 1024 = true := by
  decide +kernel

theorem b12 : checkBatch (32768 * 10 + 1024 * 12) 1024 = true := by
  decide +kernel

theorem b13 : checkBatch (32768 * 10 + 1024 * 13) 1024 = true := by
  decide +kernel

theorem b14 : checkBatch (32768 * 10 + 1024 * 14) 1024 = true := by
  decide +kernel

theorem b15 : checkBatch (32768 * 10 + 1024 * 15) 1024 = true := by
  decide +kernel

theorem b16 : checkBatch (32768 * 10 + 1024 * 16) 1024 = true := by
  decide +kernel

theorem b17 : checkBatch (32768 * 10 + 1024 * 17) 1024 = true := by
  decide +kernel

theorem b18 : checkBatch (32768 * 10 + 1024 * 18) 1024 = true := by
  decide +kernel

theorem b19 : checkBatch (32768 * 10 + 1024 * 19) 1024 = true := by
  decide +kernel

theorem b20 : checkBatch (32768 * 10 + 1024 * 20) 1024 = true := by
  decide +kernel

theorem b21 : checkBatch (32768 * 10 + 1024 * 21) 1024 = true := by
  decide +kernel

theorem b22 : checkBatch (32768 * 10 + 1024 * 22) 1024 = true := by
  decide +kernel

theorem b23 : checkBatch (32768 * 10 + 1024 * 23) 1024 = true := by
  decide +kernel

theorem b24 : checkBatch (32768 * 10 + 1024 * 24) 1024 = true := by
  decide +kernel

theorem b25 : checkBatch (32768 * 10 + 1024 * 25) 1024 = true := by
  decide +kernel

theorem b26 : checkBatch (32768 * 10 + 1024 * 26) 1024 = true := by
  decide +kernel

theorem b27 : checkBatch (32768 * 10 + 1024 * 27) 1024 = true := by
  decide +kernel

theorem b28 : checkBatch (32768 * 10 + 1024 * 28) 1024 = true := by
  decide +kernel

theorem b29 : checkBatch (32768 * 10 + 1024 * 29) 1024 = true := by
  decide +kernel

theorem b30 : checkBatch (32768 * 10 + 1024 * 30) 1024 = true := by
  decide +kernel

theorem b31 : checkBatch (32768 * 10 + 1024 * 31) 1024 = true := by
  decide +kernel

theorem part : checkBatch (32768 * 10) 32768 = true :=
  checkBatch_chunks (32768 * 10) 1024 32 fun m hm =>
    match m, hm with
    | 0, _ => b00
    | 1, _ => b01
    | 2, _ => b02
    | 3, _ => b03
    | 4, _ => b04
    | 5, _ => b05
    | 6, _ => b06
    | 7, _ => b07
    | 8, _ => b08
    | 9, _ => b09
    | 10, _ => b10
    | 11, _ => b11
    | 12, _ => b12
    | 13, _ => b13
    | 14, _ => b14
    | 15, _ => b15
    | 16, _ => b16
    | 17, _ => b17
    | 18, _ => b18
    | 19, _ => b19
    | 20, _ => b20
    | 21, _ => b21
    | 22, _ => b22
    | 23, _ => b23
    | 24, _ => b24
    | 25, _ => b25
    | 26, _ => b26
    | 27, _ => b27
    | 28, _ => b28
    | 29, _ => b29
    | 30, _ => b30
    | 31, _ => b31
    | _ + 32, h => absurd h (by omega)

end GeneralizedBeal.Sieve235.Part10

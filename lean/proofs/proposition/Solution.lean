-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.StatisticalMechanics.LongRangeSwap.LeeReductionInvertibility

open Matrix
open D5.S3.StatisticalMechanics.LongRangeSwap.LeeCollisionExit
open D5.S3.StatisticalMechanics.LongRangeSwap.LeeReductionInvertibility

private theorem lee_weight_eq {N : ℕ} (μ : Fin N → ℝ) (a b : Fin N) :
    B μ (a, b) (b, a) = LeeReductionTarget.weight μ a b := by
  rcases lt_trichotomy a b with hab | he | hba
  · simp [B, LeeReductionTarget.weight, hab, hab.ne, hab.ne', not_lt_of_ge hab.le]
  · subst b
    simp [B, LeeReductionTarget.weight]
  · simp [B, LeeReductionTarget.weight, hba, hba.ne, hba.ne', not_lt_of_ge hba.le]

private theorem lee_weightPrime_eq {N : ℕ} (μ : Fin N → ℝ) (a b : Fin N) :
    Bprime μ (a, b) (b, a) = LeeReductionTarget.weightPrime μ a b := by
  rcases lt_trichotomy a b with hab | he | hba
  · simp [Bprime, LeeReductionTarget.weightPrime, hab, hab.ne, hab.ne', not_lt_of_ge hab.le]
  · subst b
    simp [Bprime, LeeReductionTarget.weightPrime]
  · simp [Bprime, LeeReductionTarget.weightPrime, hba, hba.ne, hba.ne', not_lt_of_ge hba.le]

private theorem lee_calB_eq {N n : ℕ} (μ : Fin N → ℝ) (j i : ℕ)
    (h : j + i - 2 + 1 < n) :
    LeeReductionTarget.calB (n := n) μ j i = calB μ j i := by
  classical
  ext π ν
  have he : ((calB μ j i) *ᵥ
      (fun w : Fin n → Fin N => if w = ν then (1 : ℝ) else 0)) π =
      calB μ j i π ν := by
    simp [Matrix.mulVec, dotProduct, mul_ite]
  simp only [calB_mulVec μ j i h] at he
  rw [← he]
  simp [LeeReductionTarget.calB, h, lee_weight_eq, LeeReductionTarget.swapWord,
    swapWord]
  split <;> rename_i hswap <;> simp [hswap]

private theorem lee_calBprime_eq {N n : ℕ} (μ : Fin N → ℝ) (j i : ℕ)
    (h : j + i - 2 + 1 < n) :
    LeeReductionTarget.calBprime (n := n) μ j i = calBprime μ j i := by
  classical
  ext π ν
  have he : ((calBprime μ j i) *ᵥ
      (fun w : Fin n → Fin N => if w = ν then (1 : ℝ) else 0)) π =
      calBprime μ j i π ν := by
    simp [Matrix.mulVec, dotProduct, mul_ite]
  simp only [calBprime_mulVec μ j i h] at he
  rw [← he]
  simp [LeeReductionTarget.calBprime, h, lee_weightPrime_eq, LeeReductionTarget.swapWord,
    swapWord]
  split <;> rename_i hswap <;> simp [hswap]

private theorem lee_A_eq {N n : ℕ} (μ : Fin N → ℝ) (j : ℕ) (hj : 1 ≤ j) :
    ∀ k, j + k + 1 ≤ n →
      LeeReductionTarget.A (n := n) μ j k = A μ j k := by
  intro k
  induction k with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro hk
    simp only [LeeReductionTarget.A, A]
    rw [lee_calB_eq μ j (k + 2) (by omega),
      lee_calBprime_eq μ j (k + 1) (by omega), ih (by omega)]

theorem wishpool_solution : wishpool_target_prop := by
  intro N n j k hN hn hj hk μ hμ
  rw [lee_A_eq μ j hj k hk]
  exact D5.S3.StatisticalMechanics.LongRangeSwap.LeeReductionInvertibility.result
    N n j k hN hn hj hk μ hμ

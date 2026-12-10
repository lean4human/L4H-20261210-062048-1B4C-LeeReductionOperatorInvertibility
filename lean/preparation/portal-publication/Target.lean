import Mathlib

open Matrix

noncomputable def LeeReductionTarget.weight {N : ℕ} (μ : Fin N → ℝ) (a b : Fin N) : ℝ :=
  if a = b then μ a else if b < a then 1 else 0

noncomputable def LeeReductionTarget.weightPrime {N : ℕ} (μ : Fin N → ℝ) (a b : Fin N) : ℝ :=
  if a = b then 1 - μ a else if a < b then 1 else 0

def LeeReductionTarget.swapWord {N n : ℕ} (s : ℕ) (h : s + 1 < n)
    (w : Fin n → Fin N) : Fin n → Fin N :=
  w ∘ Equiv.swap ⟨s, by omega⟩ ⟨s + 1, h⟩

noncomputable def LeeReductionTarget.calB {N n : ℕ} (μ : Fin N → ℝ)
    (j i : ℕ) : Matrix (Fin n → Fin N) (Fin n → Fin N) ℝ := by
  classical
  exact if h : j + i - 2 + 1 < n then
    fun π ν =>
      if LeeReductionTarget.swapWord (j + i - 2) h π = ν then
        LeeReductionTarget.weight μ (π ⟨j + i - 2, by omega⟩) (π ⟨j + i - 2 + 1, h⟩)
      else 0
    else 0

noncomputable def LeeReductionTarget.calBprime {N n : ℕ} (μ : Fin N → ℝ)
    (j i : ℕ) : Matrix (Fin n → Fin N) (Fin n → Fin N) ℝ := by
  classical
  exact if h : j + i - 2 + 1 < n then
    fun π ν =>
      if LeeReductionTarget.swapWord (j + i - 2) h π = ν then
        LeeReductionTarget.weightPrime μ (π ⟨j + i - 2, by omega⟩) (π ⟨j + i - 2 + 1, h⟩)
      else 0
    else 0

noncomputable def LeeReductionTarget.A {N n : ℕ} (μ : Fin N → ℝ)
    (j : ℕ) : ℕ → Matrix (Fin n → Fin N) (Fin n → Fin N) ℝ
  | 0 => 1
  | k + 1 => 1 - LeeReductionTarget.calB μ j (k + 2) * (LeeReductionTarget.A μ j k)⁻¹ * LeeReductionTarget.calBprime μ j (k + 1)

def wishpool_target_prop : Prop :=
  ∀ (N n j k : ℕ), 1 ≤ N → 2 ≤ n → 1 ≤ j →
    j + k + 1 ≤ n → ∀ μ : Fin N → ℝ, (∀ a, 0 ≤ μ a ∧ μ a ≤ 1) →
      IsUnit (LeeReductionTarget.A (n := n) μ j k)

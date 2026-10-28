import C0.FiniteFourier
import C0.Prop48Remark42
import Mathlib.Tactic

/-!
# Translation of the finite cotangent kernel

This file proves the conductor-translation law for the concrete kernel in
the manuscript from the period relation of the character. The proof groups
the terms indexed by `k` and `k + m`; it does not postulate a shift law for
the kernel itself.
-/

set_option autoImplicit false

noncomputable section

namespace DirichletHeat.C0.CotangentKernelShift

open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.Prop48Remark42

/-- The cotangent shifts by a half-period on either side give the same
negative tangent. These identities also hold at poles, since Lean's complex
division is total. -/
theorem cot_add_half_pi (z : ℂ) :
    Complex.cot (z + (Real.pi : ℂ) / 2) = -Complex.tan z := by
  rw [Complex.cot, Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two,
    Complex.tan]
  ring

theorem cot_sub_half_pi (z : ℂ) :
    Complex.cot (z - (Real.pi : ℂ) / 2) = -Complex.tan z := by
  rw [Complex.cot, Complex.cos_sub_pi_div_two, Complex.sin_sub_pi_div_two,
    Complex.tan]
  ring

/-- Splitting the interval `1,...,2m` into two blocks pairs the terms `k`
and `k+m`. -/
theorem sum_Icc_one_two_mul_eq_pairs (f : ℕ → ℂ) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 (2 * m), f k) =
      ∑ k ∈ Finset.Icc 1 m, (f k + f (k + m)) := by
  have hIcc (n : ℕ) : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  let A := Finset.Ico 1 (m + 1)
  let B := Finset.Ico (m + 1) (2 * m + 1)
  have hdisj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro k hkA hkB
    simp only [A, B, Finset.mem_Ico] at hkA hkB
    omega
  have hunion : A ∪ B = Finset.Ico 1 (2 * m + 1) := by
    dsimp [A, B]
    exact Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)
  have hshift :
      (∑ k ∈ A, f (k + m)) = ∑ k ∈ B, f k := by
    have h := Finset.sum_Ico_add' f 1 (m + 1) m
    have hinterval : Finset.Ico (1 + m) ((m + 1) + m) = B := by
      dsimp [B]
      congr 1 <;> omega
    rw [hinterval] at h
    exact h
  calc
    _ = ∑ k ∈ Finset.Ico 1 (2 * m + 1), f k := by rw [hIcc]
    _ = ∑ k ∈ A ∪ B, f k := by rw [hunion]
    _ = (∑ k ∈ A, f k) + ∑ k ∈ B, f k := Finset.sum_union hdisj
    _ = (∑ k ∈ A, f k) + ∑ k ∈ A, f (k + m) := by rw [hshift]
    _ = ∑ k ∈ A, (f k + f (k + m)) := by rw [Finset.sum_add_distrib]
    _ = _ := by
      dsimp [A]
      rw [← hIcc m]

/-- The quadratic coefficient at `k+m` differs by the parity sign. -/
theorem quadraticPhase_shift (m k : ℕ) (hm : 0 < m) :
    quadraticPhase m (k + m) = (-1 : ℂ) ^ m * quadraticPhase m k := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hexp : -(Real.pi : ℂ) * Complex.I * ((k + m : ℕ) : ℂ) ^ 2 /
      (m : ℂ) =
    (-(Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 / (m : ℂ)) +
      (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) -
      (Real.pi : ℂ) * Complex.I * (m : ℂ) := by
    push_cast
    field_simp [hmC]
    ring
  have hperiod : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) = 1 := by
    have harg : -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) =
        ((-(k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      push_cast
      ring
    rw [harg]
    simpa only [Int.cast_neg, Int.cast_natCast] using
      (Complex.exp_int_mul_two_pi_mul_I (-(k : ℤ)))
  have hsign : Complex.exp (-((Real.pi : ℂ) * Complex.I) * (m : ℂ)) =
      (-1 : ℂ) ^ m := by
    rw [show -((Real.pi : ℂ) * Complex.I) * (m : ℂ) =
      (m : ℂ) * (-((Real.pi : ℂ) * Complex.I)) by ring,
      Complex.exp_nat_mul]
    have hbase : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [hbase]
  have hexp' :
      (-(Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 / (m : ℂ)) +
          (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) -
          (Real.pi : ℂ) * Complex.I * (m : ℂ) =
        (-(Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 / (m : ℂ) +
          (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)))) +
          (-((Real.pi : ℂ) * Complex.I) * (m : ℂ)) := by ring
  unfold quadraticPhase
  rw [hexp, hexp', Complex.exp_add, Complex.exp_add, hperiod, hsign]
  ring

/-- A single pair of kernel summands obeys the desired translation law. -/
theorem cotangentKernel_pair_shift
    (m k : ℕ) (hm : 0 < m) (χ : ℕ → ℂ)
    (hχ : ∀ n, χ (n + m) = χ n) (x : ℂ) :
    (χ k * quadraticPhase m k *
        Complex.cot ((Real.pi : ℂ) *
          (((x + (m : ℂ)) - (k : ℂ)) / (2 * (m : ℂ)))) +
      χ (k + m) * quadraticPhase m (k + m) *
        Complex.cot ((Real.pi : ℂ) *
          (((x + (m : ℂ)) - ((k + m : ℕ) : ℂ)) / (2 * (m : ℂ))))) =
    (-1 : ℂ) ^ m *
      (χ k * quadraticPhase m k *
          Complex.cot ((Real.pi : ℂ) *
            ((x - (k : ℂ)) / (2 * (m : ℂ)))) +
        χ (k + m) * quadraticPhase m (k + m) *
          Complex.cot ((Real.pi : ℂ) *
            ((x - ((k + m : ℕ) : ℂ)) / (2 * (m : ℂ))))) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hχk := hχ k
  have hphase := quadraticPhase_shift m k hm
  let θ : ℂ := (Real.pi : ℂ) * ((x - (k : ℂ)) / (2 * (m : ℂ)))
  have hplus : (Real.pi : ℂ) *
      (((x + (m : ℂ)) - (k : ℂ)) / (2 * (m : ℂ))) = θ + (Real.pi : ℂ) / 2 := by
    dsimp [θ]
    field_simp [hmC]
    ring
  have hminus : (Real.pi : ℂ) *
      ((x - ((k + m : ℕ) : ℂ)) / (2 * (m : ℂ))) = θ - (Real.pi : ℂ) / 2 := by
    dsimp [θ]
    push_cast
    field_simp [hmC]
    ring
  have hsecond : (Real.pi : ℂ) *
      (((x + (m : ℂ)) - ((k + m : ℕ) : ℂ)) / (2 * (m : ℂ))) = θ := by
    dsimp [θ]
    push_cast
    field_simp [hmC]
    ring
  have hsignsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, show m + m = 2 * m by omega, pow_mul]
    norm_num
  rw [hχk, hphase, hplus, hsecond, hminus,
    cot_add_half_pi, cot_sub_half_pi]
  dsimp [θ]
  linear_combination χ k * quadraticPhase m k * Complex.tan θ * hsignsq

/-- Translation law for the concrete kernel. Its only character input is
periodicity modulo `m`, a defining property of the characters in the
manuscript. -/
theorem cotangentKernel_shift
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ)
    (hχ : ∀ n, χ (n + m) = χ n) (x : ℂ) :
    cotangentKernel m χ (x + (m : ℂ)) =
      (-1 : ℂ) ^ m * cotangentKernel m χ x := by
  unfold cotangentKernel
  have hsum (x : ℂ) :=
    sum_Icc_one_two_mul_eq_pairs
      (fun k => χ k * quadraticPhase m k *
        Complex.cot ((Real.pi : ℂ) *
          ((x - (k : ℂ)) / (2 * (m : ℂ))))) m
  rw [hsum (x + (m : ℂ)), hsum x]
  let pair (y : ℂ) (k : ℕ) :=
    χ k * quadraticPhase m k *
        Complex.cot ((Real.pi : ℂ) *
          ((y - (k : ℂ)) / (2 * (m : ℂ)))) +
      χ (k + m) * quadraticPhase m (k + m) *
        Complex.cot ((Real.pi : ℂ) *
          ((y - ((k + m : ℕ) : ℂ)) / (2 * (m : ℂ))))
  have hpairs :
      (∑ k ∈ Finset.Icc 1 m, pair (x + (m : ℂ)) k) =
        (-1 : ℂ) ^ m * (∑ k ∈ Finset.Icc 1 m, pair x k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    exact cotangentKernel_pair_shift m k hm χ hχ x
  change (Real.pi : ℂ) / (2 * (m : ℂ)) *
      (∑ k ∈ Finset.Icc 1 m, pair (x + (m : ℂ)) k) =
    (-1 : ℂ) ^ m * ((Real.pi : ℂ) / (2 * (m : ℂ)) *
      (∑ k ∈ Finset.Icc 1 m, pair x k))
  calc
    _ = (Real.pi : ℂ) / (2 * (m : ℂ)) *
        ((-1 : ℂ) ^ m * (∑ k ∈ Finset.Icc 1 m, pair x k)) := by
          rw [hpairs]
    _ = _ := by ring

theorem cotangentKernel_has_shift
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ)
    (hχ : ∀ n, χ (n + m) = χ n) :
    KernelShift m (cotangentKernel m χ) := by
  intro x
  exact cotangentKernel_shift m hm χ hχ x

#print axioms cot_add_half_pi
#print axioms cot_sub_half_pi
#print axioms sum_Icc_one_two_mul_eq_pairs
#print axioms quadraticPhase_shift
#print axioms cotangentKernel_pair_shift
#print axioms cotangentKernel_shift
#print axioms cotangentKernel_has_shift

end DirichletHeat.C0.CotangentKernelShift

end

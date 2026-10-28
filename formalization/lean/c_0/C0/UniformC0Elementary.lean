import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic
import C0.ContourShiftAlgebra

/-!
# Elementary majorant for the uniform bound on `C₀`

This module formalizes the finite expression `Ω_m(y)` from the manuscript,
proves that it is non-increasing, and derives the pointwise cotangent-kernel
bound on a branch midpoint line. The only conductor condition is `m > 0`;
the character norm and quadratic-phase norm bounds are proved from their
definitions and structure.
-/

set_option autoImplicit false

noncomputable section

namespace DirichletHeat.C0.UniformC0Elementary

open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.FiniteFourier

/-- On the first quadrant, `sin x ≥ x cos x`. -/
private def sinGap (x : ℝ) : ℝ := Real.sin x - x * Real.cos x

theorem sin_ge_mul_cos_on_quarter (x : ℝ)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ Real.pi / 4) :
    x * Real.cos x ≤ Real.sin x := by
  let D : Set ℝ := Set.Icc 0 (Real.pi / 4)
  have hconv : Convex ℝ D := convex_Icc _ _
  have hcont : ContinuousOn sinGap D := by
    change ContinuousOn (fun y : ℝ => Real.sin y - y * Real.cos y) D
    fun_prop
  have hdiff : DifferentiableOn ℝ sinGap (interior D) := by
    change DifferentiableOn ℝ (fun y : ℝ => Real.sin y - y * Real.cos y) (interior D)
    fun_prop
  have hderiv : ∀ y : ℝ, deriv sinGap y = y * Real.sin y := by
    intro y
    have hprod := (hasDerivAt_id y).mul (Real.hasDerivAt_cos y)
    have hdiff := (Real.hasDerivAt_sin y).sub hprod
    have hformula : HasDerivAt sinGap (y * Real.sin y) y := by
      convert hdiff using 1
      · rfl
      · dsimp only [id]
        ring
    exact hformula.deriv
  have hmono : MonotoneOn sinGap D := by
    apply monotoneOn_of_deriv_nonneg hconv hcont hdiff
    intro y hy
    rw [show D = Set.Icc 0 (Real.pi / 4) by rfl, interior_Icc,
      Set.mem_Ioo] at hy
    have hy₀ : 0 ≤ y := hy.1.le
    rw [hderiv]
    exact mul_nonneg hy₀ (Real.sin_nonneg_of_nonneg_of_le_pi hy₀ (by linarith))
  have hxD : x ∈ D := ⟨hx₀, hx₁⟩
  have hzeroMem : (0 : ℝ) ∈ D := by
    change (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 4)
    exact ⟨le_rfl, by positivity⟩
  have hle := hmono hzeroMem hxD hx₀
  have hzero : sinGap 0 = 0 := by simp [sinGap]
  rw [hzero] at hle
  unfold sinGap at hle
  linarith

/-- Squaring the preceding estimate gives the trigonometric inequality used
in the cotangent bound. -/
theorem sin_sq_ge_sq_mul_cos_sq (a : ℝ)
    (ha : |a| ≤ Real.pi / 4) :
    a ^ 2 * Real.cos a ^ 2 ≤ Real.sin a ^ 2 := by
  have hnonneg : 0 ≤ |a| := abs_nonneg _
  have hquarter : |a| ≤ Real.pi / 4 := ha
  have hsin := sin_ge_mul_cos_on_quarter |a| hnonneg hquarter
  have hsinabs : |Real.sin a| = Real.sin |a| :=
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [ha, Real.pi_pos])
  have hcosabs : Real.cos |a| = Real.cos a := Real.cos_abs a
  have hsinPos : 0 ≤ Real.sin |a| :=
    Real.sin_nonneg_of_nonneg_of_le_pi hnonneg (by linarith [ha, Real.pi_pos])
  have hprodPos : 0 ≤ |a| * Real.cos |a| :=
    mul_nonneg hnonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩)
  have hsumPos : 0 ≤ Real.sin |a| + |a| * Real.cos |a| :=
    add_nonneg hsinPos hprodPos
  have hfactored : 0 ≤
      (Real.sin |a| - |a| * Real.cos |a|) *
        (Real.sin |a| + |a| * Real.cos |a|) :=
    mul_nonneg (sub_nonneg.mpr hsin) hsumPos
  have hsquare : |a| ^ 2 * Real.cos |a| ^ 2 ≤ Real.sin |a| ^ 2 := by
    nlinarith [hfactored]
  have hsinSq : Real.sin a ^ 2 = Real.sin |a| ^ 2 := by
    rw [← hsinabs, sq_abs]
  have hcosSq : Real.cos |a| ^ 2 = Real.cos a ^ 2 := by rw [hcosabs]
  calc
    a ^ 2 * Real.cos a ^ 2 = |a| ^ 2 * Real.cos |a| ^ 2 := by rw [sq_abs, hcosSq]
    _ ≤ Real.sin |a| ^ 2 := hsquare
    _ = Real.sin a ^ 2 := hsinSq.symm

/-- Hyperbolic sine dominates its argument in absolute value. -/
theorem sq_le_sinh_sq (b : ℝ) : b ^ 2 ≤ Real.sinh b ^ 2 := by
  have h' : |b| ≤ |Real.sinh b| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg b)
  have hsquares := (sq_le_sq₀ (abs_nonneg b) (abs_nonneg (Real.sinh b))).2 h'
  simpa only [sq_abs] using hsquares

/-- The squared modulus of `sin (a+ib)` has the familiar real form. -/
theorem sin_norm_sq_formula (a b : ℝ) :
    Complex.normSq (Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)) =
      Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hsinForm : Complex.sin z =
      (Real.sin a * Real.cosh b : ℝ) +
        (Real.cos a * Real.sinh b : ℝ) * Complex.I := by
    simpa [z] using Complex.sin_add_mul_I (a : ℂ) (b : ℂ)
  change Complex.normSq (Complex.sin z) = _
  rw [hsinForm, Complex.normSq_add_mul_I]
  simp only [mul_pow]
  rw [Real.cosh_sq]
  nlinarith [Real.sin_sq_add_cos_sq a]

/-- Exact modulus identity for the complex cotangent at `a+ib`. -/
theorem cot_norm_sq_formula (a b : ℝ)
    (hsin : Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I) ≠ 0) :
    ‖Complex.cot ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 =
      1 + Real.cos (2 * a) /
        (Real.sin a ^ 2 + Real.sinh b ^ 2) := by
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hsinNorm : Complex.normSq (Complex.sin z) =
      Real.sin a ^ 2 + Real.sinh b ^ 2 := by
    simpa [z] using sin_norm_sq_formula a b
  have hcosForm : Complex.cos z =
      (Real.cos a * Real.cosh b : ℝ) -
        (Real.sin a * Real.sinh b : ℝ) * Complex.I := by
    simpa [z] using Complex.cos_add_mul_I (a : ℂ) (b : ℂ)
  have hcosNorm : Complex.normSq (Complex.cos z) =
      Real.cos a ^ 2 + Real.sinh b ^ 2 := by
    rw [hcosForm]
    have hform : (Real.cos a * Real.cosh b : ℝ) -
        (Real.sin a * Real.sinh b : ℝ) * Complex.I =
        (Real.cos a * Real.cosh b : ℝ) +
          (-(Real.sin a * Real.sinh b) : ℝ) * Complex.I := by
      rw [sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg]
    rw [hform, Complex.normSq_add_mul_I]
    simp only [mul_pow]
    rw [Real.cosh_sq]
    nlinarith [Real.sin_sq_add_cos_sq a]
  have hden : 0 < Real.sin a ^ 2 + Real.sinh b ^ 2 := by
    have hz : 0 < ‖Complex.sin z‖ := norm_pos_iff.mpr (by simpa [z] using hsin)
    have hzsq : 0 < Complex.normSq (Complex.sin z) := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_pos hz 2
    have hnsin : Complex.normSq (Complex.sin z) =
        Real.sin a ^ 2 + Real.sinh b ^ 2 := by
      simpa [z] using sin_norm_sq_formula a b
    rw [hnsin] at hzsq
    exact hzsq
  have hdenne : Real.sin a ^ 2 + Real.sinh b ^ 2 ≠ 0 := ne_of_gt hden
  have hcos2 : Real.cos (2 * a) = Real.cos a ^ 2 - Real.sin a ^ 2 := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq a]
  calc
    ‖Complex.cot z‖ ^ 2 = (‖Complex.cos z‖ / ‖Complex.sin z‖) ^ 2 := by
      rw [show Complex.cot z = Complex.cos z / Complex.sin z by rfl,
        Complex.norm_div]
    _ = Complex.normSq (Complex.cos z) / Complex.normSq (Complex.sin z) := by
      rw [div_pow]
      rw [← Complex.normSq_eq_norm_sq (Complex.cos z)]
      rw [← Complex.normSq_eq_norm_sq (Complex.sin z)]
    _ = (Real.cos a ^ 2 + Real.sinh b ^ 2) /
        (Real.sin a ^ 2 + Real.sinh b ^ 2) := by rw [hcosNorm, hsinNorm]
    _ = 1 + Real.cos (2 * a) /
        (Real.sin a ^ 2 + Real.sinh b ^ 2) := by
      rw [hcos2]
      field_simp [hdenne]
      ring

/-- The elementary pointwise cotangent estimate used on a cotangent-kernel
contour. -/
theorem cot_norm_le_one_add_inv_sqrt (a b : ℝ)
    (ha : |a| ≤ Real.pi / 2)
    (hsin : Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I) ≠ 0) :
    ‖Complex.cot ((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤
      1 + 1 / Real.sqrt (a ^ 2 + b ^ 2) := by
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hformula := cot_norm_sq_formula a b (by simpa [z] using hsin)
  have hformulaZ : ‖Complex.cot z‖ ^ 2 =
      1 + Real.cos (2 * a) /
        (Real.sin a ^ 2 + Real.sinh b ^ 2) := by
    simpa [z] using hformula
  have hden : 0 < Real.sin a ^ 2 + Real.sinh b ^ 2 := by
    have hz : 0 < ‖Complex.sin z‖ := norm_pos_iff.mpr (by simpa [z] using hsin)
    have hzsq : 0 < Complex.normSq (Complex.sin z) := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_pos hz 2
    have hnsin : Complex.normSq (Complex.sin z) =
        Real.sin a ^ 2 + Real.sinh b ^ 2 := by
      simpa [z] using sin_norm_sq_formula a b
    rw [hnsin] at hzsq
    exact hzsq
  have hnormNonneg : 0 ≤ ‖Complex.cot z‖ := norm_nonneg _
  by_cases haquarter : |a| ≤ Real.pi / 4
  · have hcosNonneg : 0 ≤ Real.cos (2 * a) := by
      have haI : -(Real.pi / 4) ≤ a ∧ a ≤ Real.pi / 4 := abs_le.mp haquarter
      have hmem : 2 * a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor <;> nlinarith [haI.1, haI.2]
      exact Real.cos_nonneg_of_mem_Icc hmem
    have hsinSq := sin_sq_ge_sq_mul_cos_sq a haquarter
    have hcosLower : Real.cos (2 * a) ≤ Real.cos a ^ 2 := by
      rw [Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq a]
    have hsinLower : a ^ 2 * Real.cos (2 * a) ≤ Real.sin a ^ 2 :=
      (mul_le_mul_of_nonneg_left hcosLower (sq_nonneg a)).trans hsinSq
    have hsinhLower := sq_le_sinh_sq b
    have hcosAtMostOne : Real.cos (2 * a) ≤ 1 := Real.cos_le_one _
    have hdenLower : Real.cos (2 * a) * (a ^ 2 + b ^ 2) ≤
        Real.sin a ^ 2 + Real.sinh b ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hcosAtMostOne), hsinLower, hsinhLower]
    have hSnonneg : 0 ≤ a ^ 2 + b ^ 2 := by positivity
    have hSpos : 0 < a ^ 2 + b ^ 2 := by
      by_contra hnot
      have heq : a ^ 2 + b ^ 2 = 0 := le_antisymm (le_of_not_gt hnot) hSnonneg
      have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      subst a
      subst b
      exact hsin (by simp)
    have hratio : Real.cos (2 * a) /
        (Real.sin a ^ 2 + Real.sinh b ^ 2) ≤ 1 / (a ^ 2 + b ^ 2) := by
      rw [div_le_div_iff₀ hden hSpos]
      simpa [one_mul] using hdenLower
    have hsq := hformula
    rw [show Complex.cot ((a : ℂ) + (b : ℂ) * Complex.I) = Complex.cot z by rfl] at hsq
    have hsqBound : ‖Complex.cot z‖ ^ 2 ≤ 1 + 1 / (a ^ 2 + b ^ 2) := by
      rw [hformulaZ]
      linarith
    have hright : 0 ≤ 1 + 1 / Real.sqrt (a ^ 2 + b ^ 2) := by positivity
    have hsqrtpos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.2 hSpos
    have hrightSq : 1 + 1 / (a ^ 2 + b ^ 2) ≤
        (1 + 1 / Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
      have hinv : 0 ≤ 1 / Real.sqrt (a ^ 2 + b ^ 2) := by positivity
      have hInvSq : (1 / Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 =
          1 / (a ^ 2 + b ^ 2) := by
        rw [div_pow, one_pow, Real.sq_sqrt hSnonneg]
      nlinarith [hInvSq]
    exact (sq_le_sq₀ hnormNonneg hright).mp (hsqBound.trans hrightSq)
  · have hcosNonpos : Real.cos (2 * a) ≤ 0 := by
      have habs : |2 * a| = 2 * |a| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlow : Real.pi / 2 ≤ 2 * |a| := by
        have : Real.pi / 4 < |a| := lt_of_not_ge haquarter
        nlinarith [Real.pi_pos]
      have hupp : 2 * |a| ≤ Real.pi := by nlinarith [ha, Real.pi_pos]
      rw [← Real.cos_abs (2 * a), habs]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hlow (by linarith [hupp, Real.pi_pos])
    have hratio : Real.cos (2 * a) /
        (Real.sin a ^ 2 + Real.sinh b ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hcosNonpos hden.le
    have hsqBound : ‖Complex.cot z‖ ^ 2 ≤ 1 := by
      rw [hformulaZ]
      linarith
    have hle : ‖Complex.cot z‖ ≤ 1 := by
      nlinarith [sq_nonneg (‖Complex.cot z‖ - 1)]
    have htarget : 0 ≤ 1 / Real.sqrt (a ^ 2 + b ^ 2) := by positivity
    calc
      ‖Complex.cot ((a : ℂ) + (b : ℂ) * Complex.I)‖ = ‖Complex.cot z‖ := by rfl
      _ ≤ 1 := hle
      _ ≤ 1 + 1 / Real.sqrt (a ^ 2 + b ^ 2) := by linarith

/-- The complex cotangent has period `π`, with no domain restriction since
Lean's totalized cotangent is used at its poles as well. -/
theorem cot_add_int_mul_pi (z : ℂ) (n : ℤ) :
    Complex.cot (z + (n : ℂ) * (Real.pi : ℂ)) = Complex.cot z := by
  have harg : 2 * Complex.I * (z + (n : ℂ) * (Real.pi : ℂ)) =
      2 * Complex.I * z + n * (2 * (Real.pi : ℂ) * Complex.I) := by
    ring
  have hexp : Complex.exp (2 * Complex.I *
      (z + (n : ℂ) * (Real.pi : ℂ))) = Complex.exp (2 * Complex.I * z) := by
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [Complex.cot_eq_exp_ratio, Complex.cot_eq_exp_ratio, hexp]

/-- The pointwise cotangent estimate remains valid after reducing an angle
by any integral multiple of its period. -/
theorem cot_norm_le_one_add_inv_sqrt_after_period
    (a b : ℝ) (n : ℤ) (ha : |a| ≤ Real.pi / 2)
    (hsin : Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I) ≠ 0) :
    ‖Complex.cot ((a : ℂ) + (n : ℂ) * (Real.pi : ℂ) +
        (b : ℂ) * Complex.I)‖ ≤
      1 + 1 / Real.sqrt (a ^ 2 + b ^ 2) := by
  have harg : (a : ℂ) + (n : ℂ) * (Real.pi : ℂ) +
      (b : ℂ) * Complex.I =
        ((a : ℂ) + (b : ℂ) * Complex.I) + (n : ℂ) * (Real.pi : ℂ) := by
    ring
  rw [harg, cot_add_int_mul_pi]
  exact cot_norm_le_one_add_inv_sqrt a b ha hsin

private theorem cotangent_angle_sin_ne_zero_of_saddle_exponential
    (m : ℕ) (hm : 0 < m) (x : ℂ) (k : ℕ)
    (h : saddleExponential m x k ≠ 1) :
    Complex.sin ((Real.pi : ℂ) *
      ((x - (k : ℂ)) / (2 * (m : ℂ)))) ≠ 0 := by
  intro hsin
  obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp hsin
  apply h
  unfold saddleExponential
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have harg : (Real.pi : ℂ) * Complex.I * (x - (k : ℂ)) / (m : ℂ) =
      2 * Complex.I * ((Real.pi : ℂ) *
        ((x - (k : ℂ)) / (2 * (m : ℂ)))) := by
    field_simp [hmC]
  have hperiod : 2 * Complex.I * ((n : ℂ) * (Real.pi : ℂ)) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [harg, hn, hperiod, Complex.exp_int_mul_two_pi_mul_I]

/-- Character values have modulus at most one; this is derived from the
Dirichlet-character structure, rather than imposed on the kernel. -/
theorem character_norm_le_one {m : ℕ} (χ : DirichletCharacter ℂ m)
    (k : ZMod m) : ‖χ k‖ ≤ 1 := χ.norm_le_one k

private theorem quadraticPhase_norm_one (m k : ℕ) (hm : 0 < m) :
    ‖quadraticPhase m k‖ = 1 := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have harg :
      -(Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 / (m : ℂ) =
        (-(Real.pi * (k : ℝ) ^ 2 / (m : ℝ)) : ℝ) * Complex.I := by
    push_cast
    field_simp [hmC]
  rw [quadraticPhase, harg, Complex.norm_exp_ofReal_mul_I]

private theorem character_norm_eq_coprime {m : ℕ}
    (χ : DirichletCharacter ℂ m) (k : ℕ) :
    ‖χ (k : ZMod m)‖ = if Nat.Coprime k m then 1 else 0 := by
  by_cases hcop : Nat.Coprime k m
  · have hu : IsUnit (k : ZMod m) := (ZMod.isUnit_iff_coprime k m).2 hcop
    rw [← hu.unit_spec, χ.unit_norm_eq_one hu.unit]
    simp [hcop]
  · have hunit : ¬ IsUnit (k : ZMod m) := fun hu =>
      hcop ((ZMod.isUnit_iff_coprime k m).1 hu)
    rw [χ.map_nonunit hunit, norm_zero]
    simp [hcop]

private theorem character_norm_sum_Ico (m n : ℕ)
    (χ : DirichletCharacter ℂ m) :
    (∑ k ∈ Finset.Ico n (n + m), ‖χ (k : ZMod m)‖) = (m.totient : ℝ) := by
  calc
    (∑ k ∈ Finset.Ico n (n + m), ‖χ (k : ZMod m)‖) =
        ∑ k ∈ Finset.Ico n (n + m),
          if Nat.Coprime k m then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      exact character_norm_eq_coprime χ k
    _ = (({k ∈ Finset.Ico n (n + m) | Nat.Coprime k m}.card : ℕ) : ℝ) := by
      rw [Finset.sum_boole]
    _ = (m.totient : ℝ) := by
      congr 1
      simpa [Nat.coprime_comm] using (Nat.filter_coprime_Ico_eq_totient m n)

private theorem character_norm_sum_Icc (m : ℕ) (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) :
    (∑ k ∈ Finset.Icc 1 (2 * m), ‖χ (k : ZMod m)‖) =
      2 * (m.totient : ℝ) := by
  have hsplit :
      (∑ k ∈ Finset.Ico 1 (2 * m + 1), ‖χ (k : ZMod m)‖) =
        (∑ k ∈ Finset.Ico 1 (m + 1), ‖χ (k : ZMod m)‖) +
        (∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), ‖χ (k : ZMod m)‖) := by
    exact (Finset.sum_Ico_consecutive
      (fun k : ℕ => ‖χ (k : ZMod m)‖)
      (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ 2 * m + 1)).symm
  have hfirst :
      (∑ k ∈ Finset.Ico 1 (m + 1), ‖χ (k : ZMod m)‖) = (m.totient : ℝ) := by
    simpa [Nat.add_comm] using (character_norm_sum_Ico m 1 χ)
  have hsecond :
      (∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), ‖χ (k : ZMod m)‖) =
        (m.totient : ℝ) := by
    have hend : m + 1 + m = 2 * m + 1 := by omega
    rw [← hend]
    exact character_norm_sum_Ico m (m + 1) χ
  have hIcc : Finset.Icc 1 (2 * m) = Finset.Ico 1 (2 * m + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, hsplit, hfirst, hsecond]
  ring

private theorem int_emod_toNat_eq_zmod_val
    (n : ℕ) (hn : 0 < n) (z : ℤ) :
    (z % (n : ℤ)).toNat = (z : ZMod n).val := by
  letI : NeZero n := ⟨hn.ne'⟩
  have hne : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnonneg : 0 ≤ z % (n : ℤ) := Int.emod_nonneg _ hne
  have hcast : (((z % (n : ℤ)).toNat : ℕ) : ℤ) =
      (((z : ZMod n).val : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hnonneg, ZMod.val_intCast]
  exact_mod_cast hcast

/-- A half-integer crossing makes the cotangent kernel bounded on the full
slanted line. The nonintegral-crossing condition needed by the general contour
lemma is proved here from the actual half-integer parameter. -/
theorem halfInteger_kernel_bounded (m M : ℕ) (hm : 0 < m)
    (χ : ℕ → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      ‖cotangentKernel m χ
        (((M : ℝ) + 1 / 2 : ℝ) + lineDirection * (u : ℂ))‖ ≤ C := by
  let δ : ℝ := (M : ℝ) + 1 / 2
  have hδ : δ ∉ Set.range (fun n : ℤ => (n : ℝ)) := by
    dsimp [δ]
    exact DirichletHeat.C0.GaussianFourierSum.real_not_integer_of_between_consecutive_ints
      (M : ℤ) ((M : ℝ) + 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C, hC, hbound⟩ :=
    DirichletHeat.C0.ContourShiftAlgebra.cotangentKernel_norm_bounded_on_saddleLine
      m hm χ δ hδ
  refine ⟨C, hC, ?_⟩
  intro u
  simpa [δ] using hbound u

/-- The reciprocal distance term in the kernel majorant. -/
def omegaTerm (y a : ℝ) : ℝ := 1 / max y a

/-- The finite majorant from the manuscript. -/
def omega (m : ℕ) (y : ℝ) : ℝ :=
  Real.pi * (m.totient : ℝ) / (m : ℝ) +
    2 * ∑ j ∈ Finset.range m,
      omegaTerm y (((j : ℝ) + 1 / 2) / Real.sqrt 2)

/-- The half-grid index associated with a residue modulo `2m`. -/
def halfGridIndex (m r : ℕ) : ℕ :=
  if r < m then r else 2 * m - 1 - r

/-- The half-grid index of the residue attached to a branch point `M` and a
kernel index `k`. -/
def branchHalfGridIndex (m M k : ℕ) : ℕ :=
  halfGridIndex m ((((M : ℤ) - (k : ℤ)) % (2 * (m : ℤ))).toNat)

/-- Summing over all residues modulo `2m` counts each absolute half-grid
distance twice. This is the finite counting identity behind the factor `2`
in the manuscript's majorant. -/
theorem sum_halfGridIndex (m : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range (2 * m), f (halfGridIndex m r)) =
      2 * ∑ j ∈ Finset.range m, f j := by
  rw [show 2 * m = m + m by omega, Finset.sum_range_add]
  have hfirst :
      (∑ r ∈ Finset.range m, f (halfGridIndex m r)) =
        ∑ r ∈ Finset.range m, f r := by
    apply Finset.sum_congr rfl
    intro r hr
    simp [halfGridIndex, Finset.mem_range.mp hr]
  have hsecond :
      (∑ r ∈ Finset.range m, f (halfGridIndex m (m + r))) =
        ∑ r ∈ Finset.range m, f (m - 1 - r) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hrlt : r < m := Finset.mem_range.mp hr
    have hmpos : 0 < m := by omega
    have hnot : ¬ m + r < m := by omega
    simp [halfGridIndex, hnot]
    congr 1
    omega
  rw [hfirst, hsecond, Finset.sum_range_reflect]
  ring

/-- Translation and reflection modulo `2m` preserve the sum over all
residues. This removes the arbitrary branch location `M` from the distance
count. -/
theorem sum_halfGridIndex_zmod_shift (m M : ℕ) (hm : 0 < m)
    (f : ℕ → ℝ) :
    (∑ r : Fin (2 * m),
      f (halfGridIndex m (((M : ZMod (2 * m)) - 1 - (r.val : ZMod (2 * m))).val))) =
      ∑ r : Fin (2 * m), f (halfGridIndex m r.val) := by
  have hN : 2 * m ≠ 0 := by omega
  letI : NeZero (2 * m) := ⟨hN⟩
  let e : Fin (2 * m) ≃ ZMod (2 * m) := {
    toFun := fun r : Fin (2 * m) => (r.val : ZMod (2 * m))
    invFun := fun z : ZMod (2 * m) => ⟨z.val, z.val_lt⟩
    left_inv := by
      intro r
      apply Fin.ext
      change ((r.val : ZMod (2 * m)).val) = r.val
      exact ZMod.val_natCast_of_lt r.isLt
    right_inv := by intro z; simp }
  let a : ZMod (2 * m) := (M : ZMod (2 * m)) - 1
  calc
    (∑ r : Fin (2 * m),
        f (halfGridIndex m (((M : ZMod (2 * m)) - 1 -
          (r.val : ZMod (2 * m))).val))) =
      ∑ z : ZMod (2 * m), f (halfGridIndex m (a - z).val) := by
        apply Fintype.sum_equiv e
        intro r
        congr 1
    _ = ∑ z : ZMod (2 * m), f (halfGridIndex m z.val) := by
        rw [← (Equiv.subLeft a).sum_comp]
        simp [Equiv.subLeft_apply, sub_sub_cancel]
    _ = ∑ r : Fin (2 * m), f (halfGridIndex m r.val) := by
        symm
        apply Fintype.sum_equiv e
        intro r
        congr 1
        have hrval : (e r).val = r.val := by
          simp [e, ZMod.val_natCast_of_lt r.isLt]
        exact congrArg (halfGridIndex m) hrval.symm

private theorem halfGridIndex_le_both (m r : ℕ) (hr : r < 2 * m) :
    halfGridIndex m r ≤ r ∧ halfGridIndex m r ≤ 2 * m - 1 - r := by
  by_cases h : r < m
  · simp [halfGridIndex, h]
    omega
  · simp [halfGridIndex, h]
    omega

/-- Every integer half-step in a fixed residue class stays at least as far
from zero as the representative in the symmetric half-grid. This is the
arithmetic input that makes the cotangent estimate independent of the branch
index. -/
theorem halfGridIndex_half_le_abs_int (m : ℕ) (hm : 0 < m) (q : ℤ) :
    ((halfGridIndex m (q % (2 * (m : ℤ))).toNat : ℝ) + 1 / 2) ≤
      |(q : ℝ) + 1 / 2| := by
  let period : ℤ := 2 * (m : ℤ)
  let rem : ℤ := q % period
  let r : ℕ := rem.toNat
  have hmZ : 0 < (m : ℤ) := by exact_mod_cast hm
  have hperiod : 0 < period := by dsimp [period]; omega
  have hperiodNe : period ≠ 0 := ne_of_gt hperiod
  have hremNonneg : 0 ≤ rem := by
    dsimp [rem]
    exact Int.emod_nonneg _ hperiodNe
  have hremLt : rem < period := by
    dsimp [rem]
    exact Int.emod_lt_of_pos _ hperiod
  have hrCast : (r : ℝ) = (rem : ℝ) := by
    dsimp [r]
    exact_mod_cast Int.toNat_of_nonneg hremNonneg
  have hrLt : r < 2 * m := by
    dsimp [r]
    exact Int.toNat_lt hremNonneg |>.2 (by
      have : rem < (2 * (m : ℤ)) := by simpa [period] using hremLt
      exact this)
  have hdecomp : rem + period * (q / period) = q := by
    dsimp [rem, period]
    exact Int.emod_add_mul_ediv q (2 * (m : ℤ))
  have hidx := halfGridIndex_le_both m r hrLt
  by_cases hquot : 0 ≤ q / period
  · have hqLower : (r : ℝ) + 1 / 2 ≤ (q : ℝ) + 1 / 2 := by
      have hdecompR : (rem : ℝ) + (period : ℝ) * ((q / period : ℤ) : ℝ) = (q : ℝ) := by
        exact_mod_cast hdecomp
      have hquotR : 0 ≤ ((q / period : ℤ) : ℝ) := by exact_mod_cast hquot
      have hperiodR : 0 < (period : ℝ) := by exact_mod_cast hperiod
      rw [hrCast]
      nlinarith
    have hqNonneg : 0 ≤ (q : ℝ) + 1 / 2 := by
      have hremNonnegR : 0 ≤ (rem : ℝ) := by exact_mod_cast hremNonneg
      have hdecompR : (rem : ℝ) + (period : ℝ) * ((q / period : ℤ) : ℝ) = (q : ℝ) := by
        exact_mod_cast hdecomp
      have hquotR : 0 ≤ ((q / period : ℤ) : ℝ) := by exact_mod_cast hquot
      have hperiodR : 0 ≤ (period : ℝ) := by exact_mod_cast hperiod.le
      nlinarith
    rw [abs_of_nonneg hqNonneg]
    have hidxR : (halfGridIndex m r : ℝ) ≤ r := by exact_mod_cast hidx.1
    linarith
  · have hquotNeg : q / period ≤ -1 := by omega
    have hqUpper : (q : ℝ) + 1 / 2 ≤ -((2 * m - 1 - r : ℕ) : ℝ) - 1 / 2 := by
      have hdecompR : (rem : ℝ) + (period : ℝ) * ((q / period : ℤ) : ℝ) = (q : ℝ) := by
        exact_mod_cast hdecomp
      have hquotR : ((q / period : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hquotNeg
      have hperiodR : 0 < (period : ℝ) := by exact_mod_cast hperiod
      have hremR : (rem : ℝ) = (r : ℝ) := hrCast.symm
      have hperiodEq : (period : ℝ) = 2 * (m : ℝ) := by
        dsimp [period]
        push_cast
        ring
      have hdistCast : ((2 * m - 1 - r : ℕ) : ℝ) =
          2 * (m : ℝ) - 1 - (r : ℝ) := by
        calc
          ((2 * m - 1 - r : ℕ) : ℝ) = (2 * m - 1 : ℕ) - (r : ℝ) := by
            rw [Nat.cast_sub (by omega : r ≤ 2 * m - 1)]
          _ = 2 * (m : ℝ) - 1 - (r : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
            push_cast
            ring
      rw [hremR, hperiodEq] at hdecompR
      rw [hdistCast]
      push_cast
      nlinarith
    have hBnonneg : 0 ≤ ((2 * m - 1 - r : ℕ) : ℝ) + 1 / 2 := by positivity
    have hqNonpos : (q : ℝ) + 1 / 2 ≤ 0 := by linarith
    rw [abs_of_nonpos hqNonpos]
    have hidxR : (halfGridIndex m r : ℝ) ≤ ((2 * m - 1 - r : ℕ) : ℝ) :=
      by exact_mod_cast hidx.2
    linarith

private theorem sum_branch_halfGridIndex (m M : ℕ) (hm : 0 < m)
    (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 (2 * m),
      f (branchHalfGridIndex m M k)) =
      2 * ∑ j ∈ Finset.range m, f j := by
  have hm2 : 0 < 2 * m := by omega
  letI : NeZero (2 * m) := ⟨by omega⟩
  have hbij := Finset.sum_bij
    (s := Finset.Icc 1 (2 * m)) (t := (Finset.univ : Finset (Fin (2 * m))))
    (f := fun k => f (branchHalfGridIndex m M k))
    (g := fun r => f (halfGridIndex m
      (((M : ZMod (2 * m)) - 1 - (r.val : ZMod (2 * m))).val)))
    (fun k hk => ⟨k - 1, by
      have hk' := Finset.mem_Icc.mp hk
      omega⟩)
    (by intro k hk; exact Finset.mem_univ _)
    (by
      intro k hk₁ l hk₂ hkl
      have hk₁' := Finset.mem_Icc.mp hk₁
      have hk₂' := Finset.mem_Icc.mp hk₂
      have hvals : k - 1 = l - 1 := by
        simpa using congrArg Fin.val hkl
      omega)
    (by
      intro r hr
      refine ⟨r.val + 1, ?_, ?_⟩
      · simp only [Finset.mem_Icc]
        omega
      · apply Fin.ext
        simp)
    (by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hmod := int_emod_toNat_eq_zmod_val (2 * m) hm2
        ((M : ℤ) - (k : ℤ))
      have hcast : (((M : ℤ) - (k : ℤ) : ℤ) : ZMod (2 * m)) =
          (M : ZMod (2 * m)) - (k : ZMod (2 * m)) := by
        push_cast
        ring
      have hkval : (((k - 1 : ℕ) : ZMod (2 * m))) =
          (k : ZMod (2 * m)) - 1 := by
        have hkpos : 1 ≤ k := hk'.1
        have hkcast : ((k - 1 : ℕ) : ZMod (2 * m)) + 1 =
            (k : ZMod (2 * m)) := by
          rw [Nat.cast_sub hkpos]
          simp
        exact eq_sub_iff_add_eq.mpr hkcast
      have harg : ((M : ZMod (2 * m)) - 1 - ((k - 1 : ℕ) : ZMod (2 * m))) =
          (M : ZMod (2 * m)) - (k : ZMod (2 * m)) := by
        rw [hkval]
        ring
      have hval :
          ((M : ZMod (2 * m)) - 1 - ((k - 1 : ℕ) : ZMod (2 * m))).val =
            (((M : ℤ) - (k : ℤ)) % (2 * (m : ℤ))).toNat := by
        calc
          _ = (((M : ℤ) - (k : ℤ) : ℤ) : ZMod (2 * m)).val := by
            rw [harg, hcast]
          _ = _ := hmod.symm
      dsimp [branchHalfGridIndex]
      exact congrArg f (congrArg (halfGridIndex m) hval.symm))
  calc
    (∑ k ∈ Finset.Icc 1 (2 * m), f (branchHalfGridIndex m M k)) =
        ∑ r : Fin (2 * m), f (halfGridIndex m
          (((M : ZMod (2 * m)) - 1 - (r.val : ZMod (2 * m))).val)) := hbij
    _ = ∑ r : Fin (2 * m), f (halfGridIndex m r.val) :=
      sum_halfGridIndex_zmod_shift m M hm f
    _ = 2 * ∑ j ∈ Finset.range m, f j := by
      rw [Fin.sum_univ_eq_sum_range (fun r => f (halfGridIndex m r)) (2 * m),
        sum_halfGridIndex]

private theorem cotangent_slope_bound
    (m : ℕ) (hm : 0 < m) (r y : ℝ) (n : ℤ) (j : ℕ)
    (hred : |r + y| ≤ (m : ℝ))
    (hgrid : (j : ℝ) + 1 / 2 ≤ |r|)
    (hsin : Complex.sin
      ((Real.pi : ℂ) * (((r + y : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        (2 * (m : ℂ))) ≠ 0) :
    ‖Complex.cot
      ((Real.pi : ℂ) / (2 * (m : ℂ)) * ((r + y : ℝ) : ℂ) +
        (n : ℂ) * (Real.pi : ℂ) +
        ((Real.pi : ℂ) / (2 * (m : ℂ)) * (y : ℂ)) * Complex.I)‖ ≤
      1 + (2 * (m : ℝ) / Real.pi) *
        omegaTerm |y| (((j : ℝ) + 1 / 2) / Real.sqrt 2) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hscale : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
  let a : ℝ := Real.pi / (2 * (m : ℝ)) * (r + y)
  let b : ℝ := Real.pi / (2 * (m : ℝ)) * y
  let A : ℝ := max |y| (((j : ℝ) + 1 / 2) / Real.sqrt 2)
  have ha : |a| ≤ Real.pi / 2 := by
    dsimp [a]
    rw [abs_mul, abs_of_pos hscale]
    rw [abs_le] at hred
    have hbound : |r + y| ≤ (m : ℝ) := abs_le.mpr hred
    have hmul : Real.pi / (2 * (m : ℝ)) * (m : ℝ) = Real.pi / 2 := by
      field_simp [hmR.ne']
    have hle := mul_le_mul_of_nonneg_left hbound hscale.le
    rw [hmul] at hle
    exact hle
  have hsin' : Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I) ≠ 0 := by
    intro h
    apply hsin
    have harg : (Real.pi : ℂ) *
        (((r + y : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
          (2 * (m : ℂ)) = (a : ℂ) + (b : ℂ) * Complex.I := by
      dsimp [a, b]
      push_cast
      field_simp [show (m : ℂ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hm)]
    rw [harg]
    exact h
  have hcot := cot_norm_le_one_add_inv_sqrt_after_period a b n ha hsin'
  have hgrid' : ((j : ℝ) + 1 / 2) / Real.sqrt 2 ≤ |r| / Real.sqrt 2 :=
    div_le_div_of_nonneg_right hgrid (le_of_lt hsqrt2)
  have hY : |y| ≤ Real.sqrt ((r + y) ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs y]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (r + y)]
  have hrad_nonneg : 0 ≤ (r + y) ^ 2 + y ^ 2 := by positivity
  have hR : |r| / Real.sqrt 2 ≤
      Real.sqrt ((r + y) ^ 2 + y ^ 2) := by
    have hsq : (|r| / Real.sqrt 2) ^ 2 = r ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
    have hsqle : (|r| / Real.sqrt 2) ^ 2 ≤
        (Real.sqrt ((r + y) ^ 2 + y ^ 2)) ^ 2 := by
      rw [hsq, Real.sq_sqrt hrad_nonneg]
      nlinarith [sq_nonneg (r + 2 * y)]
    exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsqle
  have hdist : A ≤ Real.sqrt ((r + y) ^ 2 + y ^ 2) := by
    dsimp [A]
    exact max_le_iff.mpr ⟨hY, le_trans hgrid' hR⟩
  have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
  have hdist_sq : A ^ 2 ≤ (r + y) ^ 2 + y ^ 2 := by
    have hsqrt := Real.sq_sqrt hrad_nonneg
    nlinarith [sq_nonneg (Real.sqrt ((r + y) ^ 2 + y ^ 2) - A)]
  have hrad : a ^ 2 + b ^ 2 =
      (Real.pi / (2 * (m : ℝ))) ^ 2 * ((r + y) ^ 2 + y ^ 2) := by
    dsimp [a, b]
    ring
  have hscaled_sq : (Real.pi / (2 * (m : ℝ)) * A) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdist_sq
      (sq_nonneg (Real.pi / (2 * (m : ℝ))))
    rw [hrad]
    nlinarith [hmul]
  have hscaled : Real.pi / (2 * (m : ℝ)) * A ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    apply (sq_le_sq₀ (mul_nonneg hscale.le hA_nonneg)
      (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2)]
    exact hscaled_sq
  have hApos : 0 < A := by
    dsimp [A]
    apply lt_of_lt_of_le ?_ (le_max_right _ _)
    positivity
  have hscaled_pos : 0 < Real.pi / (2 * (m : ℝ)) * A :=
    mul_pos hscale hApos
  have hinv : 1 / Real.sqrt (a ^ 2 + b ^ 2) ≤
      1 / (Real.pi / (2 * (m : ℝ)) * A) :=
    one_div_le_one_div_of_le hscaled_pos hscaled
  have hinv' : 1 / (Real.pi / (2 * (m : ℝ)) * A) =
      (2 * (m : ℝ) / Real.pi) * omegaTerm |y|
        (((j : ℝ) + 1 / 2) / Real.sqrt 2) := by
    dsimp [omegaTerm, A]
    field_simp [Real.pi_ne_zero]
  calc
    ‖Complex.cot
        ((Real.pi : ℂ) / (2 * (m : ℂ)) * ((r + y : ℝ) : ℂ) +
          (n : ℂ) * (Real.pi : ℂ) +
          ((Real.pi : ℂ) / (2 * (m : ℂ)) * (y : ℂ)) * Complex.I)‖
        ≤ 1 + 1 / Real.sqrt (a ^ 2 + b ^ 2) := by
          convert hcot using 1 <;> dsimp [a, b] <;> push_cast <;> ring
    _ ≤ 1 + 1 / (Real.pi / (2 * (m : ℝ)) * A) := by linarith
    _ = 1 + (2 * (m : ℝ) / Real.pi) *
        omegaTerm |y| (((j : ℝ) + 1 / 2) / Real.sqrt 2) := by rw [hinv']

private theorem midpoint_cotangent_term_bound
    (m M k : ℕ) (hm : 0 < m) (u : ℝ) :
    ‖Complex.cot ((Real.pi : ℂ) *
        ((((M : ℝ) + 1 / 2 : ℝ) + lineDirection * (u : ℂ) - (k : ℂ)) /
          (2 * (m : ℂ))))‖ ≤
      1 + (2 * (m : ℝ) / Real.pi) * omegaTerm
        |(((M : ℝ) + 1 / 2 : ℝ) + lineDirection * (u : ℂ)).im|
        ((((halfGridIndex m
          ((((M : ℤ) - (k : ℤ)) % (2 * (m : ℤ))).toNat) : ℝ) + 1 / 2) /
          Real.sqrt 2)) := by
  let δ : ℝ := (M : ℝ) + 1 / 2
  let x : ℂ := (δ : ℂ) + lineDirection * (u : ℂ)
  let y : ℝ := x.im
  let q : ℤ := (M : ℤ) - (k : ℤ)
  have hδ : δ ∉ Set.range (fun n : ℤ => (n : ℝ)) := by
    dsimp [δ]
    exact DirichletHeat.C0.GaussianFourierSum.real_not_integer_of_between_consecutive_ints
      (M : ℤ) ((M : ℝ) + 1 / 2) (by norm_num) (by norm_num)
  have hre : x.re = (M : ℝ) + 1 / 2 + x.im := by
    dsimp [x, δ]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      DirichletHeat.C0.ContourShiftAlgebra.lineDirection_re_eq_im]
  have hqreal : x.re - (k : ℝ) = (q : ℝ) + 1 / 2 + y := by
    rw [hre]
    dsimp [q, y]
    push_cast
    ring
  have hperiod : 0 < 2 * (m : ℝ) := by positivity
  obtain ⟨n, hnred, _⟩ := existsUnique_sub_zsmul_mem_Ioc hperiod
    (x.re - (k : ℝ)) (-(m : ℝ))
  let q₀ : ℤ := q - 2 * (m : ℤ) * n
  have hred_eq : x.re - (k : ℝ) - (n : ℝ) * (2 * (m : ℝ)) =
      (q₀ : ℝ) + 1 / 2 + y := by
    rw [hqreal]
    dsimp [q₀, q]
    push_cast
    ring
  have hred_mem :
      x.re - (k : ℝ) - (n : ℝ) * (2 * (m : ℝ)) ∈
        Set.Ioc (-(m : ℝ)) (m : ℝ) := by
    rcases Set.mem_Ioc.mp hnred with ⟨hlo, hhi⟩
    constructor
    · simpa [zsmul_eq_mul] using hlo
    · have htop : -(m : ℝ) + 2 * (m : ℝ) = (m : ℝ) := by ring
      rw [htop] at hhi
      simpa [zsmul_eq_mul] using hhi
  have hred : |(q₀ : ℝ) + 1 / 2 + y| ≤ (m : ℝ) := by
    rw [← hred_eq]
    apply abs_le.mpr
    exact ⟨le_of_lt hred_mem.1, hred_mem.2⟩
  have hq₀mod : q₀ % (2 * (m : ℤ)) = q % (2 * (m : ℤ)) := by
    rw [show q₀ = q + (2 * (m : ℤ)) * (-n) by dsimp [q₀]; ring]
    exact Int.add_mul_emod_self_left q (2 * (m : ℤ)) (-n)
  have hgridBound := halfGridIndex_half_le_abs_int m hm q₀
  let j : ℕ := halfGridIndex m (q₀ % (2 * (m : ℤ))).toNat
  have hgrid : (j : ℝ) + 1 / 2 ≤ |(q₀ : ℝ) + 1 / 2| := by
    simpa [j] using hgridBound
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hxk : x - (k : ℂ) =
      (((q₀ : ℝ) + 1 / 2 + y : ℝ) : ℂ) +
        (y : ℂ) * Complex.I + (2 * (m : ℂ)) * (n : ℂ) := by
    apply Complex.ext
    · have hreal : x.re - (k : ℝ) =
        (q₀ : ℝ) + 1 / 2 + y + (n : ℝ) * (2 * (m : ℝ)) := by
          rw [← hred_eq]
          ring
      simp [Complex.sub_re, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, y]
      linarith
    · simp [Complex.sub_im, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, y]
  have hangle : (Real.pi : ℂ) * ((x - (k : ℂ)) / (2 * (m : ℂ))) =
      (Real.pi : ℂ) / (2 * (m : ℂ)) *
          (((q₀ : ℝ) + 1 / 2 + y : ℝ) : ℂ) +
        (n : ℂ) * (Real.pi : ℂ) +
          ((Real.pi : ℂ) / (2 * (m : ℂ)) * (y : ℂ)) * Complex.I := by
    rw [hxk]
    field_simp [hmC]
    push_cast
    ring
  have hnoPole := DirichletHeat.C0.GaussianFourierSum.saddleLine_noPole_of_not_int
    m hm δ hδ u k
  have hsinOrig := cotangent_angle_sin_ne_zero_of_saddle_exponential
    m hm x k (by simpa [x] using hnoPole)
  let r : ℝ := (q₀ : ℝ) + 1 / 2
  let a : ℝ := Real.pi / (2 * (m : ℝ)) * (r + y)
  let b : ℝ := Real.pi / (2 * (m : ℝ)) * y
  have hredSin : Complex.sin
      ((Real.pi : ℂ) * (((r + y : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        (2 * (m : ℂ))) ≠ 0 := by
    intro hz
    have harg : (Real.pi : ℂ) / (2 * (m : ℂ)) *
        (((q₀ : ℝ) + 1 / 2 + y : ℝ) : ℂ) +
        ((Real.pi : ℂ) / (2 * (m : ℂ)) * (y : ℂ)) * Complex.I =
      (Real.pi : ℂ) * (((r + y : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        (2 * (m : ℂ)) := by
      dsimp [r]
      push_cast
      field_simp [hmC]
    have hredZero : Complex.sin
        ((Real.pi : ℂ) / (2 * (m : ℂ)) *
          (((q₀ : ℝ) + 1 / 2 + y : ℝ) : ℂ) +
          ((Real.pi : ℂ) / (2 * (m : ℂ)) * (y : ℂ)) * Complex.I) = 0 := by
      rw [harg]
      exact hz
    have hzero : Complex.sin
        ((Real.pi : ℂ) / (2 * (m : ℂ)) *
          (((q₀ : ℝ) + 1 / 2 + y : ℝ) : ℂ) +
          (n : ℂ) * (Real.pi : ℂ) +
          ((Real.pi : ℂ) / (2 * (m : ℂ)) * (y : ℂ)) * Complex.I) = 0 := by
      rw [show
        (Real.pi : ℂ) / (2 * (m : ℂ)) *
            (((q₀ : ℝ) + 1 / 2 + y : ℝ) : ℂ) +
          (n : ℂ) * (Real.pi : ℂ) +
          ((Real.pi : ℂ) / (2 * (m : ℂ)) * (y : ℂ)) * Complex.I =
          ((Real.pi : ℂ) / (2 * (m : ℂ)) *
              (((q₀ : ℝ) + 1 / 2 + y : ℝ) : ℂ) +
            ((Real.pi : ℂ) / (2 * (m : ℂ)) * (y : ℂ)) * Complex.I) +
            (n : ℂ) * (Real.pi : ℂ) by ring]
      rw [Complex.sin_antiperiodic.add_int_mul_eq]
      have hcast : (((q₀ : ℝ) + 1 / 2 + y : ℝ) : ℂ) =
          (q₀ : ℂ) + (1 / 2 : ℂ) + (y : ℂ) := by
        push_cast
        ring
      rw [hredZero]
      simp
    apply hsinOrig
    rw [hangle]
    exact hzero
  have hbound := cotangent_slope_bound m hm r y n j hred hgrid hredSin
  have hangle' : (Real.pi : ℂ) * ((x - (k : ℂ)) / (2 * (m : ℂ))) =
      (Real.pi : ℂ) / (2 * (m : ℂ)) * ((r + y : ℝ) : ℂ) +
        (n : ℂ) * (Real.pi : ℂ) +
          ((Real.pi : ℂ) / (2 * (m : ℂ)) * (y : ℂ)) * Complex.I := by
    rw [hangle]
  rw [hangle']
  have hidx : j = halfGridIndex m
      ((((M : ℤ) - (k : ℤ)) % (2 * (m : ℤ))).toNat) := by
    dsimp [j, q₀, q]
    rw [hq₀mod]
  simpa [y, x, δ, j, hidx] using hbound

/-- The cotangent kernel on a branch midpoint line is bounded by the
majorant from the manuscript. The character and quadratic phase bounds are
derived from their definitions and character structure. -/
theorem midpoint_cotangent_kernel_norm_le_omega
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m) (u : ℝ) :
    let x : ℂ := ((M : ℝ) + 1 / 2 : ℝ) + lineDirection * (u : ℂ)
    ‖cotangentKernel m (fun k => χ (k : ZMod m)) x‖ ≤ omega m |x.im| := by
  let x : ℂ := ((M : ℝ) + 1 / 2 : ℝ) + lineDirection * (u : ℂ)
  let y : ℝ := |x.im|
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hcoef : ‖(Real.pi : ℂ) / (2 * (m : ℂ))‖ =
      Real.pi / (2 * (m : ℝ)) := by
    rw [Complex.norm_div, Complex.norm_real, Complex.norm_mul,
      Complex.norm_ofNat, Complex.norm_natCast]
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hmR]
  have hcoef_nonneg : 0 ≤ Real.pi / (2 * (m : ℝ)) := by positivity
  have hsum :
      ‖∑ k ∈ Finset.Icc 1 (2 * m),
          χ (k : ZMod m) * quadraticPhase m k *
            Complex.cot ((Real.pi : ℂ) *
              ((x - (k : ℂ)) / (2 * (m : ℂ))))‖ ≤
        2 * (m.totient : ℝ) +
          (2 * (m : ℝ) / Real.pi) *
            (2 * ∑ j ∈ Finset.range m,
              omegaTerm y (((j : ℝ) + 1 / 2) / Real.sqrt 2)) := by
    calc
      _ ≤ ∑ k ∈ Finset.Icc 1 (2 * m),
          ‖χ (k : ZMod m) * quadraticPhase m k *
            Complex.cot ((Real.pi : ℂ) *
              ((x - (k : ℂ)) / (2 * (m : ℂ))))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 (2 * m),
          (‖χ (k : ZMod m)‖ +
            (2 * (m : ℝ) / Real.pi) * omegaTerm y
              (((branchHalfGridIndex m M k : ℝ) + 1 / 2) / Real.sqrt 2)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hcot := midpoint_cotangent_term_bound m M k hm u
        have hcot' : ‖Complex.cot ((Real.pi : ℂ) *
            ((x - (k : ℂ)) / (2 * (m : ℂ))))‖ ≤
            1 + (2 * (m : ℝ) / Real.pi) * omegaTerm y
              (((branchHalfGridIndex m M k : ℝ) + 1 / 2) / Real.sqrt 2) := by
          simpa [x, y, branchHalfGridIndex] using hcot
        have hchi := character_norm_le_one χ (k : ZMod m)
        have hweight : 0 ≤ (2 * (m : ℝ) / Real.pi) * omegaTerm y
            (((branchHalfGridIndex m M k : ℝ) + 1 / 2) / Real.sqrt 2) := by
          apply mul_nonneg (by positivity)
          dsimp [omegaTerm]
          apply one_div_nonneg.mpr
          exact le_of_lt (lt_of_lt_of_le (by positivity) (le_max_right _ _))
        calc
          _ = ‖χ (k : ZMod m)‖ *
              ‖Complex.cot ((Real.pi : ℂ) *
                ((x - (k : ℂ)) / (2 * (m : ℂ))))‖ := by
                rw [norm_mul, norm_mul, quadraticPhase_norm_one m k hm]
                ring
          _ ≤ ‖χ (k : ZMod m)‖ *
              (1 + (2 * (m : ℝ) / Real.pi) * omegaTerm y
                (((branchHalfGridIndex m M k : ℝ) + 1 / 2) / Real.sqrt 2)) :=
                mul_le_mul_of_nonneg_left hcot' (norm_nonneg _)
          _ ≤ ‖χ (k : ZMod m)‖ +
              (2 * (m : ℝ) / Real.pi) * omegaTerm y
                (((branchHalfGridIndex m M k : ℝ) + 1 / 2) / Real.sqrt 2) := by
                nlinarith [mul_le_mul_of_nonneg_right hchi hweight]
      _ = (∑ k ∈ Finset.Icc 1 (2 * m), ‖χ (k : ZMod m)‖) +
          (2 * (m : ℝ) / Real.pi) *
            (∑ k ∈ Finset.Icc 1 (2 * m),
              omegaTerm y (((branchHalfGridIndex m M k : ℝ) + 1 / 2) /
                Real.sqrt 2)) := by
        simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * (m.totient : ℝ) +
          (2 * (m : ℝ) / Real.pi) *
            (2 * ∑ j ∈ Finset.range m,
              omegaTerm y (((j : ℝ) + 1 / 2) / Real.sqrt 2)) := by
        rw [character_norm_sum_Icc m hm χ,
          sum_branch_halfGridIndex m M hm
            (fun j => omegaTerm y (((j : ℝ) + 1 / 2) / Real.sqrt 2))]
  dsimp only [cotangentKernel, x]
  rw [norm_mul, hcoef]
  calc
    Real.pi / (2 * (m : ℝ)) *
        ‖∑ k ∈ Finset.Icc 1 (2 * m),
          χ (k : ZMod m) * quadraticPhase m k *
            Complex.cot ((Real.pi : ℂ) *
              ((x - (k : ℂ)) / (2 * (m : ℂ))))‖ ≤
      Real.pi / (2 * (m : ℝ)) *
        (2 * (m.totient : ℝ) +
          (2 * (m : ℝ) / Real.pi) *
            (2 * ∑ j ∈ Finset.range m,
              omegaTerm y (((j : ℝ) + 1 / 2) / Real.sqrt 2))) :=
      mul_le_mul_of_nonneg_left hsum hcoef_nonneg
    _ = omega m y := by
      unfold omega
      field_simp [Real.pi_ne_zero, hmR.ne']



private theorem omegaTerm_antitone_in_y (a : ℝ) (ha : 0 < a) :
    Antitone (fun y : ℝ => omegaTerm y a) := by
  intro y₁ y₂ hy
  have hmax : max y₁ a ≤ max y₂ a := max_le_max_right a hy
  have hpos : 0 < max y₁ a := lt_of_lt_of_le ha (le_max_right _ _)
  have hpos₂ : 0 < max y₂ a := lt_of_lt_of_le ha (le_max_right _ _)
  dsimp [omegaTerm]
  exact one_div_le_one_div_of_le hpos hmax

/-- The manuscript's kernel majorant is non-increasing in its height argument. -/
theorem omega_antitone (m : ℕ) : Antitone (omega m) := by
  intro y₁ y₂ hy
  have hsum :
      (∑ j ∈ Finset.range m,
        omegaTerm y₂ (((j : ℝ) + 1 / 2) / Real.sqrt 2)) ≤
      ∑ j ∈ Finset.range m,
        omegaTerm y₁ (((j : ℝ) + 1 / 2) / Real.sqrt 2) := by
    apply Finset.sum_le_sum
    intro j hj
    apply omegaTerm_antitone_in_y _ (by positivity) hy
  unfold omega
  have hmul := mul_le_mul_of_nonneg_left hsum
    (show (0 : ℝ) ≤ 2 by norm_num)
  linarith

/-- On the slanted line of slope one, the vertical coordinate and the
distance of the real offset from a half-integer control the Euclidean
distance. This is the geometric step used after reducing the cotangent
argument modulo its period. -/
theorem slope_distance_lower (r y : ℝ) :
    max |y| (|r| / Real.sqrt 2) ≤ Real.sqrt ((r + y) ^ 2 + y ^ 2) := by
  have hnonneg : 0 ≤ (r + y) ^ 2 + y ^ 2 := by positivity
  have hge_y : y ^ 2 ≤ (r + y) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (r + y)]
  have hge_r : r ^ 2 / 2 ≤ (r + y) ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (r + 2 * y)]
  have hsqrt_y : |y| ≤ Real.sqrt ((r + y) ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs y]
    exact Real.sqrt_le_sqrt hge_y
  have hsqrt_r : |r| / Real.sqrt 2 ≤ Real.sqrt ((r + y) ^ 2 + y ^ 2) := by
    have htwo : 0 < (2 : ℝ) := by norm_num
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 htwo
    have hsq : (|r| / Real.sqrt 2) ^ 2 = r ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
    have hleft : 0 ≤ |r| / Real.sqrt 2 := by positivity
    have hsquare : (|r| / Real.sqrt 2) ^ 2 ≤
        (Real.sqrt ((r + y) ^ 2 + y ^ 2)) ^ 2 := by
      rw [hsq, Real.sq_sqrt hnonneg]
      exact hge_r
    exact (sq_le_sq₀ hleft (Real.sqrt_nonneg _)).mp hsquare
  exact max_le_iff.mpr ⟨hsqrt_y, hsqrt_r⟩

#print axioms sin_ge_mul_cos_on_quarter
#print axioms sin_sq_ge_sq_mul_cos_sq
#print axioms sq_le_sinh_sq
#print axioms sin_norm_sq_formula
#print axioms cot_norm_sq_formula
#print axioms cot_norm_le_one_add_inv_sqrt
#print axioms cot_add_int_mul_pi
#print axioms cot_norm_le_one_add_inv_sqrt_after_period
#print axioms character_norm_le_one
#print axioms midpoint_cotangent_kernel_norm_le_omega
#print axioms halfInteger_kernel_bounded
#print axioms slope_distance_lower

#print axioms omegaTerm_antitone_in_y
#print axioms omega_antitone

end DirichletHeat.C0.UniformC0Elementary

end

import C0.GaussianFourierSum
import C0.CotangentKernelShift

/-!
# Algebra of the translated saddle line

This module compares the original contour with the line translated by one
conductor while keeping the Gaussian centered at the original crossing. It
proves the phase relation from the kernel shift law and the algebraic identity
from that relation and the weighted-line integral. The finite residue shift
is proved in `FiniteContourIdentity.lean`, which builds on this module; the
final theorem there combines all three identities.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace DirichletHeat.C0.ContourShiftAlgebra

open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.GaussianFourierSum
open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.CotangentKernelShift

/-- The imaginary part of the steepest-descent direction is positive. -/
theorem lineDirection_im_pos : 0 < lineDirection.im := by
  unfold lineDirection
  have harg : Complex.I * (Real.pi : ℂ) / 4 =
      (↑(Real.pi / 4) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]
  positivity

/-- The real and imaginary parts of the steepest-descent direction agree. -/
theorem lineDirection_re_eq_im : lineDirection.re = lineDirection.im := by
  unfold lineDirection
  have harg : Complex.I * (Real.pi : ℂ) / 4 =
      (↑(Real.pi / 4) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- Along the saddle line, each exponential cotangent parameter has a norm
that decays exponentially in the line parameter. The real crossing `δ` and
the integer `k` do not affect this norm. -/
theorem saddleExponential_norm_on_line
    (m : ℕ) (δ u : ℝ) (k : ℕ) :
    ‖saddleExponential m ((δ : ℂ) + lineDirection * (u : ℂ)) k‖ =
      Real.exp (-(Real.pi / (m : ℝ)) * lineDirection.im * u) := by
  let x : ℂ := (δ : ℂ) + lineDirection * (u : ℂ)
  let e : ℂ := (Real.pi : ℂ) * Complex.I * (x - (k : ℂ)) / (m : ℂ)
  have hden : (m : ℂ) = (m : ℝ) := by push_cast; rfl
  have hreal : e.re = -(Real.pi / (m : ℝ)) * x.im := by
    dsimp [e]
    rw [hden, Complex.div_ofReal_re]
    have hnum : (((Real.pi : ℂ) * Complex.I) * (x - (k : ℂ))).re =
        -Real.pi * x.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hnum]
    ring
  have him : x.im = lineDirection.im * u := by
    dsimp [x]
    simp [Complex.mul_im]
  unfold saddleExponential
  rw [Complex.norm_exp, hreal, him]
  congr 1
  ring

/-- The exponential quotient for cotangent is uniformly bounded whenever
the exponential parameter stays in a closed disc of radius less than one.
This is the tail estimate needed after expressing each cotangent summand by
`Complex.cot_pi_eq_exp_ratio`. -/
theorem exp_cotangent_ratio_norm_le
    (q : ℂ) (r : ℝ) (hq : ‖q‖ ≤ r) (hr : r < 1) :
    ‖(q + 1) / (1 - q)‖ ≤ (1 + r) / (1 - r) := by
  have hnum : ‖q + 1‖ ≤ 1 + r := by
    calc
      ‖q + 1‖ ≤ ‖q‖ + ‖(1 : ℂ)‖ := norm_add_le q 1
      _ ≤ r + 1 := by simp [hq]
      _ = 1 + r := by ring
  have hden : 1 - r ≤ ‖1 - q‖ := by
    have h := norm_sub_norm_le (1 : ℂ) q
    have h' : 1 - r ≤ 1 - ‖q‖ := by linarith [hq]
    exact le_trans h' (by simpa using h)
  have hdenpos : 0 < ‖1 - q‖ := lt_of_lt_of_le (sub_pos.mpr hr) hden
  rw [Complex.norm_div]
  calc
    ‖q + 1‖ / ‖1 - q‖ ≤ (1 + r) / ‖1 - q‖ :=
      div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ (1 + r) / (1 - r) := by
      apply div_le_div_of_nonneg_left
      · have hr0 : 0 ≤ r := le_trans (norm_nonneg q) hq
        positivity
      · exact sub_pos.mpr hr
      · exact hden

/-- On a compact interval (or any compact set), a continuous exponential
cotangent quotient with no pole has a finite bound. This is the compact
part of the line-kernel estimate; the two tails are handled by
`exp_cotangent_ratio_norm_le`. -/
theorem exp_cotangent_ratio_boundedOn_compact
    {K : Set ℝ} (hK : IsCompact K)
    (q : ℝ → ℂ) (hq : Continuous q)
    (hneq : ∀ u ∈ K, q u ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K,
      ‖(q u + 1) / (1 - q u)‖ ≤ C := by
  have hnum : ContinuousOn (fun u : ℝ => q u + 1) K :=
    hq.continuousOn.add continuousOn_const
  have hden : ContinuousOn (fun u : ℝ => 1 - q u) K :=
    continuousOn_const.sub hq.continuousOn
  have hratio : ContinuousOn
      (fun u : ℝ => (q u + 1) / (1 - q u)) K := by
    apply hnum.div hden
    intro u hu
    exact sub_ne_zero.mpr (Ne.symm (hneq u hu))
  have hnorm : ContinuousOn
      (fun u : ℝ => ‖(q u + 1) / (1 - q u)‖) K := by
    exact continuous_norm.continuousOn.comp hratio (by
      intro u hu
      exact Set.mem_univ _)
  obtain ⟨B, hB⟩ := bddAbove_def.mp (hK.bddAbove_image hnorm)
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro u hu
  exact le_trans (hB _ (Set.mem_image_of_mem _ hu)) (le_max_left _ _)

/-- A bounded measurable factor on the saddle line remains integrable after
multiplication by the Gaussian. This isolates the Gaussian-decay step from
the separate task of proving a uniform bound for the cotangent kernel. -/
theorem lineGaussian_mul_bounded_kernel_integrable
    (m : ℕ) (hm : 0 < m) (K : ℝ → ℂ) (C : ℝ)
    (hbound : ∀ u : ℝ, ‖K u‖ ≤ C)
    (hmeas : AEStronglyMeasurable
      (fun u : ℝ => lineGaussian m u * K u) volume) :
    Integrable (fun u : ℝ => lineGaussian m u * K u) := by
  let q : ℝ := 2 * Real.pi / (m : ℝ)
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hgauss : Integrable (fun u : ℝ => Real.exp (-q * u ^ 2)) := by
    exact integrable_exp_neg_mul_sq hq
  have hmajor : Integrable (fun u : ℝ => C * Real.exp (-q * u ^ 2)) :=
    hgauss.const_mul C
  apply hmajor.mono' hmeas
  filter_upwards with u
  have hline : lineGaussian m u = (Real.exp (-q * u ^ 2) : ℂ) := by
    rw [lineGaussian_eq_real_gaussian m hm u]
  rw [hline]
  simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_nonneg _)]
  calc
    Real.exp (-q * u ^ 2) * ‖K u‖ ≤ Real.exp (-q * u ^ 2) * C :=
      mul_le_mul_of_nonneg_left (hbound u) (Real.exp_nonneg _)
    _ = C * Real.exp (-q * u ^ 2) := by ring

/-- The exponential cotangent quotient is bounded uniformly on the entire
saddle line when the crossing is nonintegral. The compact middle is handled
by continuity and the tails by exponential decay. -/
theorem saddle_exp_cotangent_ratio_bounded
    (m : ℕ) (hm : 0 < m) (δ : ℝ)
    (hδ : δ ∉ Set.range (fun n : ℤ => (n : ℝ))) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      ‖(saddleExponential m ((δ : ℂ) + lineDirection * (u : ℂ)) k + 1) /
          (1 - saddleExponential m ((δ : ℂ) + lineDirection * (u : ℂ)) k)‖ ≤ C := by
  let q : ℝ → ℂ := fun u =>
    saddleExponential m ((δ : ℂ) + lineDirection * (u : ℂ)) k
  let α : ℝ := (Real.pi / (m : ℝ)) * lineDirection.im
  let r : ℝ := Real.exp (-α)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hα : 0 < α := by
    dsimp [α]
    exact mul_pos (div_pos Real.pi_pos hmR) lineDirection_im_pos
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hα)
  have hqcont : Continuous q := by
    dsimp [q]
    unfold saddleExponential
    fun_prop
  have hqnorm : ∀ u : ℝ, ‖q u‖ = Real.exp (-α * u) := by
    intro u
    rw [saddleExponential_norm_on_line m δ u k]
    congr 1
    dsimp [α]
    ring
  have hneq : ∀ u ∈ Set.Icc (-1 : ℝ) 1, q u ≠ 1 := by
    intro u hu
    dsimp [q]
    exact saddleLine_noPole_of_not_int m hm δ hδ u k
  obtain ⟨C₀, hC₀, hcompact⟩ :=
    exp_cotangent_ratio_boundedOn_compact
      (K := Set.Icc (-1 : ℝ) 1) isCompact_Icc q hqcont hneq
  refine ⟨max C₀ ((1 + r) / (1 - r)), ?_, ?_⟩
  · exact le_max_of_le_left hC₀
  · intro u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · exact le_trans (hcompact u hu) (le_max_left _ _)
    · have hright : 1 ≤ u ∨ u ≤ -1 := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hu
        rcases hu with h | h
        · right
          linarith
        · left
          linarith
      rcases hright with hright | hleft
      · have hqle : ‖q u‖ ≤ r := by
          rw [hqnorm]
          dsimp [r]
          apply Real.exp_le_exp.mpr
          nlinarith [hα, hright]
        have hquot :
            ‖(q u + 1) / (1 - q u)‖ ≤ (1 + r) / (1 - r) :=
          exp_cotangent_ratio_norm_le (q u) r hqle hr1
        simpa [q] using le_trans hquot (le_max_right _ _)
      · have hqne : q u ≠ 0 := by
          dsimp [q, saddleExponential]
          exact Complex.exp_ne_zero _
        have hqinvle : ‖(q u)⁻¹‖ ≤ r := by
          rw [norm_inv, hqnorm]
          rw [show -α * u = -(α * u) by ring, Real.exp_neg, inv_inv]
          dsimp [r]
          apply Real.exp_le_exp.mpr
          nlinarith [hα, hleft]
        have hq1 : q u ≠ 1 := by
          dsimp [q]
          exact saddleLine_noPole_of_not_int m hm δ hδ u k
        have hquotinv :
            (q u + 1) / (1 - q u) =
              -(((q u)⁻¹ + 1) / (1 - (q u)⁻¹)) := by
          field_simp [hqne, hq1]
          ring_nf
        have hquot :
            ‖((q u)⁻¹ + 1) / (1 - (q u)⁻¹)‖ ≤ (1 + r) / (1 - r) :=
          exp_cotangent_ratio_norm_le (q u)⁻¹ r hqinvle hr1
        rw [hquotinv, norm_neg]
        exact le_trans hquot (le_max_right _ _)

/-- Every quadratic phase in the cotangent kernel has modulus one. -/
theorem quadraticPhase_norm_eq_one (m k : ℕ) (hm : 0 < m) :
    ‖quadraticPhase m k‖ = 1 := by
  have hden : (m : ℂ) = (m : ℝ) := by push_cast; rfl
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have harg : -(Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 / (m : ℂ) =
      ((-(Real.pi * (k : ℝ) ^ 2 / (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
    rw [hden]
    push_cast
    field_simp [hmR]
  unfold quadraticPhase
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- The concrete cotangent kernel `W^L` is bounded on every nonintegral
saddle line. The bound may depend on the finitely many character values; no
additional boundedness assumption on the kernel is used. -/
theorem cotangentKernel_norm_bounded_on_saddleLine
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ : ℝ)
    (hδ : δ ∉ Set.range (fun n : ℤ => (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      ‖cotangentKernel m χ ((δ : ℂ) + lineDirection * (u : ℂ))‖ ≤ C := by
  classical
  let F := Finset.Icc 1 (2 * m)
  let Cq : ℕ → ℝ := fun k =>
    Classical.choose (saddle_exp_cotangent_ratio_bounded m hm δ hδ k)
  have hCq_nonneg : ∀ k, 0 ≤ Cq k := by
    intro k
    exact (Classical.choose_spec
      (saddle_exp_cotangent_ratio_bounded m hm δ hδ k)).1
  have hCq_bound : ∀ k (u : ℝ),
      ‖(saddleExponential m ((δ : ℂ) + lineDirection * (u : ℂ)) k + 1) /
          (1 - saddleExponential m ((δ : ℂ) + lineDirection * (u : ℂ)) k)‖
        ≤ Cq k := by
    intro k u
    exact (Classical.choose_spec
      (saddle_exp_cotangent_ratio_bounded m hm δ hδ k)).2 u
  let c : ℝ := Real.pi / (2 * (m : ℝ))
  let B : ℝ := c * ∑ k ∈ F, ‖χ k‖ * Cq k
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    apply mul_nonneg hc
    apply Finset.sum_nonneg
    intro k hk
    exact mul_nonneg (norm_nonneg _) (hCq_nonneg k)
  refine ⟨B, hB, ?_⟩
  intro u
  let x : ℂ := (δ : ℂ) + lineDirection * (u : ℂ)
  have hnoPole : ∀ k ∈ F, saddleExponential m x k ≠ 1 := by
    intro k hk
    dsimp [x]
    exact saddleLine_noPole_of_not_int m hm δ hδ u k
  have hkernel := cotangentKernel_eq_exponential m hm χ x hnoPole
  have hphase : ∀ k, ‖quadraticPhase m k‖ = 1 :=
    fun k => quadraticPhase_norm_eq_one m k hm
  have hratio : ∀ k ∈ F,
      ‖Complex.I * (saddleExponential m x k + 1) /
          (saddleExponential m x k - 1)‖ ≤ Cq k := by
    intro k hk
    have hden : ‖saddleExponential m x k - 1‖ =
        ‖1 - saddleExponential m x k‖ := by
      rw [show saddleExponential m x k - 1 =
        -(1 - saddleExponential m x k) by ring, norm_neg]
    calc
      _ = ‖saddleExponential m x k + 1‖ /
          ‖saddleExponential m x k - 1‖ := by
        simp
      _ = ‖saddleExponential m x k + 1‖ /
          ‖1 - saddleExponential m x k‖ := by rw [hden]
      _ = ‖(saddleExponential m x k + 1) /
          (1 - saddleExponential m x k)‖ := by
        rw [Complex.norm_div]
      _ ≤ Cq k := by
        simpa [x] using hCq_bound k u
  have hterm : ∀ k ∈ F,
      ‖χ k * quadraticPhase m k *
        (Complex.I * (saddleExponential m x k + 1) /
          (saddleExponential m x k - 1))‖ ≤ ‖χ k‖ * Cq k := by
    intro k hk
    calc
      _ = ‖χ k‖ *
          ‖Complex.I * (saddleExponential m x k + 1) /
            (saddleExponential m x k - 1)‖ := by
        simp [hphase k]
      _ ≤ ‖χ k‖ * Cq k :=
        mul_le_mul_of_nonneg_left (hratio k hk) (norm_nonneg _)
  have hsum :
      ‖∑ k ∈ F, χ k * quadraticPhase m k *
          (Complex.I * (saddleExponential m x k + 1) /
            (saddleExponential m x k - 1))‖
        ≤ ∑ k ∈ F, ‖χ k‖ * Cq k := by
    calc
      _ ≤ ∑ k ∈ F, ‖χ k * quadraticPhase m k *
            (Complex.I * (saddleExponential m x k + 1) /
              (saddleExponential m x k - 1))‖ := norm_sum_le F _
      _ ≤ ∑ k ∈ F, ‖χ k‖ * Cq k := by
        apply Finset.sum_le_sum
        intro k hk
        exact hterm k hk
  have hfactor : (Real.pi : ℂ) / (2 * (m : ℂ)) = (c : ℂ) := by
    dsimp [c]
    push_cast
    ring
  rw [hkernel]
  unfold exponentialCotangentKernel
  rw [hfactor, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hc]
  dsimp [B]
  exact mul_le_mul_of_nonneg_left hsum hc

/-- The unweighted Gaussian-cotangent integrand defining `J_m(δ)` is
integrable on every fixed nonintegral branch. This combines the kernel bound
above with continuity away from the poles and Gaussian decay. -/
theorem cotangentKernel_line_integrand_integrable
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ : ℝ)
    (hδ : δ ∉ Set.range (fun n : ℤ => (n : ℝ))) :
    Integrable (fun u : ℝ => lineGaussian m u *
      cotangentKernel m χ ((δ : ℂ) + lineDirection * (u : ℂ))) := by
  classical
  let F := Finset.Icc 1 (2 * m)
  let qk : ℕ → ℝ → ℂ := fun k u =>
    saddleExponential m ((δ : ℂ) + lineDirection * (u : ℂ)) k
  have hqcont : ∀ k, Continuous (qk k) := by
    intro k
    dsimp [qk]
    unfold saddleExponential
    fun_prop
  have hqneq : ∀ k u, qk k u ≠ 1 := by
    intro k u
    dsimp [qk]
    exact saddleLine_noPole_of_not_int m hm δ hδ u k
  have hterm : ∀ k ∈ F, Continuous (fun u : ℝ =>
      χ k * quadraticPhase m k *
        (Complex.I * (qk k u + 1) / (qk k u - 1))) := by
    intro k hk
    have hplus : Continuous (fun u : ℝ => qk k u + 1) :=
      (hqcont k).add continuous_const
    have hminus : Continuous (fun u : ℝ => qk k u - 1) :=
      (hqcont k).sub continuous_const
    have hquot : Continuous (fun u : ℝ =>
        (Complex.I * (qk k u + 1)) / (qk k u - 1)) := by
      apply (continuous_const.mul hplus).div hminus
      intro u
      exact sub_ne_zero.mpr (hqneq k u)
    have hcoeff : Continuous (fun _ : ℝ => χ k * quadraticPhase m k) :=
      continuous_const
    exact hcoeff.mul hquot
  have hsum : Continuous (fun u : ℝ =>
      ∑ k ∈ F, χ k * quadraticPhase m k *
        (Complex.I * (qk k u + 1) / (qk k u - 1))) := by
    apply continuous_finsetSum F
    intro k hk
    exact hterm k hk
  have hExp : Continuous (fun u : ℝ =>
      exponentialCotangentKernel m χ
        ((δ : ℂ) + lineDirection * (u : ℂ))) := by
    unfold exponentialCotangentKernel
    exact continuous_const.mul hsum
  have hline : Continuous (fun u : ℝ =>
      cotangentKernel m χ ((δ : ℂ) + lineDirection * (u : ℂ))) := by
    have heq : (fun u : ℝ =>
        cotangentKernel m χ ((δ : ℂ) + lineDirection * (u : ℂ))) =
      fun u : ℝ => exponentialCotangentKernel m χ
        ((δ : ℂ) + lineDirection * (u : ℂ)) := by
      funext u
      apply cotangentKernel_eq_exponential m hm χ
      intro k hk
      exact saddleLine_noPole_of_not_int m hm δ hδ u k
    rw [heq]
    exact hExp
  have hgauss : Continuous (fun u : ℝ => lineGaussian m u) := by
    unfold lineGaussian
    fun_prop
  obtain ⟨C, hC, hbound⟩ :=
    cotangentKernel_norm_bounded_on_saddleLine m hm χ δ hδ
  exact lineGaussian_mul_bounded_kernel_integrable m hm
    (fun u => cotangentKernel m χ ((δ : ℂ) + lineDirection * (u : ℂ)))
    C hbound (hgauss.mul hline).aestronglyMeasurable


/-- The Gaussian kernel on the line whose real crossing is shifted by `s`,
while the Gaussian remains centered at the original crossing `δ`. -/
def fixedGaussianShiftIntegrand
    (m : ℕ) (W : ℂ → ℂ) (δ : ℂ) (s : ℝ) (u : ℝ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
    ((s : ℂ) + lineDirection * (u : ℂ)) ^ 2) *
      W (δ + (s : ℂ) + lineDirection * (u : ℂ))

/-- Oriented integral on the shifted line, with the Gaussian still centered
at `δ`. The leading minus sign encodes the manuscript's orientation. -/
def fixedGaussianShiftContour
    (m : ℕ) (W : ℂ → ℂ) (δ : ℂ) (s : ℝ) : ℂ :=
  -(lineDirection / (2 * (Real.pi : ℂ) * Complex.I)) *
    ∫ u : ℝ, fixedGaussianShiftIntegrand m W δ s u

/-- The original-line integrand with the additional factor `exp(4π i x)`.
Its oriented integral is the phase term arising after translating the line. -/
def phaseLineIntegrand
    (m : ℕ) (W : ℂ → ℂ) (δ : ℂ) (u : ℝ) : ℂ :=
  lineGaussian m u *
    Complex.exp (4 * (Real.pi : ℂ) * Complex.I *
      (δ + lineDirection * (u : ℂ))) *
      W (δ + lineDirection * (u : ℂ))

/-- Oriented integral of the original-line integrand with its phase factor. -/
def phaseLineContour
    (m : ℕ) (W : ℂ → ℂ) (δ : ℂ) : ℂ :=
  -(lineDirection / (2 * (Real.pi : ℂ) * Complex.I)) *
    ∫ u : ℝ, phaseLineIntegrand m W δ u

/-- The phase `ρ` that appears after translating the saddle by `m`. -/
def contourBranchPhase (m : ℕ) (δ : ℂ) : ℂ :=
  (-1 : ℂ) ^ m * Complex.exp
    (-4 * (Real.pi : ℂ) * Complex.I * δ)

/-- In the paper's parametrization `δ = N + (m-p)/2`, the phase defined
from the crossing agrees with `(-1)^m exp(2π i p)`. This only uses that
`N` and `m` are integers; no condition such as `m ∣ N` is needed here. -/
theorem contourBranchPhase_eq_p_phase
    (m : ℕ) (N : ℤ) (p : ℝ) (δ : ℂ)
    (hδ : δ = (N : ℂ) + ((m : ℂ) - (p : ℂ)) / 2) :
    contourBranchPhase m δ = (-1 : ℂ) ^ m *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (p : ℂ)) := by
  have hN : Complex.exp (((-2 * N : ℤ) : ℂ) *
      (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
    exact Complex.exp_int_mul_two_pi_mul_I (-2 * N)
  have hm : Complex.exp (((-(m : ℤ)) : ℂ) *
      (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
    simpa using Complex.exp_int_mul_two_pi_mul_I (-(m : ℤ))
  have harg : -4 * (Real.pi : ℂ) * Complex.I * δ =
      (((-2 * N : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) +
        (((-(m : ℤ)) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) +
        2 * (Real.pi : ℂ) * Complex.I * (p : ℂ) := by
    rw [hδ]
    push_cast
    ring
  unfold contourBranchPhase
  rw [harg, Complex.exp_add, Complex.exp_add, hN, hm]
  ring

/-- Expanding the square on the translated line introduces the phase
`exp(4π i v u)`; the remaining constant factor is one because `m` is an
integer. -/
theorem gaussian_at_conductor_shift
    (m : ℕ) (hm : 0 < m) (u : ℝ) :
    Complex.exp ((2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
      ((m : ℂ) + lineDirection * (u : ℂ)) ^ 2) =
      lineGaussian m u * Complex.exp
        (4 * (Real.pi : ℂ) * Complex.I * lineDirection * (u : ℂ)) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have harg :
      (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
          ((m : ℂ) + lineDirection * (u : ℂ)) ^ 2 =
        (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
            (lineDirection * (u : ℂ)) ^ 2 +
          4 * (Real.pi : ℂ) * Complex.I * lineDirection * (u : ℂ) +
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    field_simp [hmC]
    ring
  have hperiod : Complex.exp
      ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
    have h := Complex.exp_nat_mul_two_pi_mul_I m
    convert h using 1
  rw [harg]
  rw [show
      (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
          (lineDirection * (u : ℂ)) ^ 2 +
        4 * (Real.pi : ℂ) * Complex.I * lineDirection * (u : ℂ) +
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      ((2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
          (lineDirection * (u : ℂ)) ^ 2 +
        4 * (Real.pi : ℂ) * Complex.I * lineDirection * (u : ℂ)) +
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
  rw [Complex.exp_add, Complex.exp_add, hperiod]
  simp [lineGaussian]

/-- Pointwise translation formula. The kernel contributes its shift sign,
and the centered Gaussian contributes the phase `ρ exp(4π i x)`. -/
theorem fixedGaussianShiftIntegrand_at_m
    (m : ℕ) (hm : 0 < m) (W : ℂ → ℂ)
    (hW : KernelShift m W) (δ : ℂ) (u : ℝ) :
    fixedGaussianShiftIntegrand m W δ (m : ℝ) u =
      contourBranchPhase m δ * phaseLineIntegrand m W δ u := by
  have hkernel : W
      (δ + (m : ℂ) + lineDirection * (u : ℂ)) =
      (-1 : ℂ) ^ m * W (δ + lineDirection * (u : ℂ)) := by
    rw [show δ + (m : ℂ) + lineDirection * (u : ℂ) =
      (δ + lineDirection * (u : ℂ)) + (m : ℂ) by ring]
    exact hW _
  have hcancel :
      Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * δ) *
          Complex.exp (4 * (Real.pi : ℂ) * Complex.I *
            (δ + lineDirection * (u : ℂ))) =
        Complex.exp (4 * (Real.pi : ℂ) * Complex.I *
          lineDirection * (u : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  change Complex.exp ((2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
      ((m : ℂ) + lineDirection * (u : ℂ)) ^ 2) *
        W (δ + (m : ℂ) + lineDirection * (u : ℂ)) = _
  rw [gaussian_at_conductor_shift m hm u, hkernel]
  unfold contourBranchPhase phaseLineIntegrand
  rw [← hcancel]
  ring

/-- The contour integral on the translated line equals `ρ` times the
phase-weighted integral on the original line. This is a parameter change and
kernel-shift calculation; it does not deform a contour across poles. -/
theorem fixedGaussianShiftContour_at_m
    (m : ℕ) (hm : 0 < m) (W : ℂ → ℂ)
    (hW : KernelShift m W) (δ : ℂ) :
    fixedGaussianShiftContour m W δ (m : ℝ) =
      contourBranchPhase m δ * phaseLineContour m W δ := by
  unfold fixedGaussianShiftContour phaseLineContour
  have hline : (fun u : ℝ => fixedGaussianShiftIntegrand m W δ (m : ℝ) u) =
      fun u => contourBranchPhase m δ * phaseLineIntegrand m W δ u := by
    funext u
    exact fixedGaussianShiftIntegrand_at_m m hm W hW δ u
  rw [hline, integral_const_mul]
  ring

/-- The phase-weighted saddle-line integrand is integrable on every branch
between consecutive integer crossings. The decomposition is the unweighted
line integrand plus the explicitly integrable cotangent correction. -/
theorem phaseLineIntegrand_integrable_of_branch
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ)
    (M : ℤ) (δ : ℝ)
    (hleft : (M : ℝ) < δ) (hright : δ < ((M + 1 : ℤ) : ℝ)) :
    Integrable (phaseLineIntegrand m (cotangentKernel m χ) (δ : ℂ)) := by
  have hδ : δ ∉ Set.range (fun n : ℤ => (n : ℝ)) :=
    real_not_integer_of_between_consecutive_ints M δ hleft hright
  have hbase : Integrable (fun u : ℝ =>
      lineGaussian m u * cotangentKernel m χ
        ((δ : ℂ) + lineDirection * (u : ℂ))) :=
    cotangentKernel_line_integrand_integrable m hm χ δ hδ
  obtain ⟨hweighted, _⟩ := orientedCotangentKernelIntegral_eq_negK_of_branch
    m hm χ M δ hleft hright
  let base : ℝ → ℂ := fun u =>
    lineGaussian m u * cotangentKernel m χ
      ((δ : ℂ) + lineDirection * (u : ℂ))
  let weighted : ℝ → ℂ := cotangentKernelLineIntegrand m χ δ
  let phase : ℝ → ℂ := phaseLineIntegrand m (cotangentKernel m χ) (δ : ℂ)
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero
      (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hexp : ∀ u : ℝ, Complex.exp
      (4 * (Real.pi : ℂ) * Complex.I *
        ((δ : ℂ) + lineDirection * (u : ℂ))) =
      Complex.exp (4 * (Real.pi : ℂ) * Complex.I * (δ : ℂ)) *
        Complex.exp (4 * (Real.pi : ℂ) * Complex.I *
          lineDirection * (u : ℂ)) := by
    intro u
    rw [show 4 * (Real.pi : ℂ) * Complex.I *
        ((δ : ℂ) + lineDirection * (u : ℂ)) =
      4 * (Real.pi : ℂ) * Complex.I * (δ : ℂ) +
        4 * (Real.pi : ℂ) * Complex.I * lineDirection * (u : ℂ) by ring,
      Complex.exp_add]
  have hpoint : ∀ u, phase u = base u + c * weighted u := by
    intro u
    dsimp [phase, base, weighted, phaseLineIntegrand,
      cotangentKernelLineIntegrand, c]
    rw [hexp u]
    field_simp [hc]
    ring_nf
  have hsum : Integrable (fun u : ℝ => base u + c * weighted u) := by
    exact hbase.add (hweighted.const_mul c)
  have hphase : Integrable phase :=
    hsum.congr (Filter.Eventually.of_forall fun u => (hpoint u).symm)
  simpa [phase] using hphase

/-- If the original kernel line integral is integrable, the step-8 weighted
integral identifies the difference between the phase-weighted and original
contours. The integrability assumptions are stated explicitly because this
is the point where the separate contour integrals must be defined as actual
Lebesgue integrals. -/
theorem phaseLineContour_sub_contourJ_eq_weightedIntegral
    (m : ℕ) (χ : ℕ → ℂ) (δ : ℝ)
    (hbase : Integrable (fun u : ℝ =>
      lineGaussian m u * cotangentKernel m χ
        ((δ : ℂ) + lineDirection * (u : ℂ))))
    (hweighted : Integrable (cotangentKernelLineIntegrand m χ δ)) :
    phaseLineContour m (cotangentKernel m χ) (δ : ℂ) -
      contourJ m (cotangentKernel m χ) (δ : ℂ) =
        -lineDirection * (∫ u : ℝ, cotangentKernelLineIntegrand m χ δ u) := by
  let base : ℝ → ℂ := fun u =>
    lineGaussian m u * cotangentKernel m χ
      ((δ : ℂ) + lineDirection * (u : ℂ))
  let weighted : ℝ → ℂ := cotangentKernelLineIntegrand m χ δ
  let phase : ℝ → ℂ := phaseLineIntegrand m (cotangentKernel m χ) (δ : ℂ)
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero
      (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hexp : ∀ u : ℝ, Complex.exp
      (4 * (Real.pi : ℂ) * Complex.I *
        ((δ : ℂ) + lineDirection * (u : ℂ))) =
      Complex.exp (4 * (Real.pi : ℂ) * Complex.I * (δ : ℂ)) *
        Complex.exp (4 * (Real.pi : ℂ) * Complex.I *
          lineDirection * (u : ℂ)) := by
    intro u
    rw [show 4 * (Real.pi : ℂ) * Complex.I *
        ((δ : ℂ) + lineDirection * (u : ℂ)) =
      4 * (Real.pi : ℂ) * Complex.I * (δ : ℂ) +
        4 * (Real.pi : ℂ) * Complex.I * lineDirection * (u : ℂ) by ring,
      Complex.exp_add]
  have hpoint : ∀ u, phase u = base u + c * weighted u := by
    intro u
    dsimp [phase, base, weighted, phaseLineIntegrand,
      cotangentKernelLineIntegrand, c]
    rw [hexp u]
    field_simp [hc]
    ring_nf
  have hphase : Integrable phase := by
    have hsum : Integrable (fun u : ℝ => base u + c * weighted u) := by
      exact hbase.add (hweighted.const_mul c)
    exact hsum.congr (Filter.Eventually.of_forall fun u => (hpoint u).symm)
  have hdiff : ∀ u, phase u - base u = c * weighted u := by
    intro u
    rw [hpoint u]
    ring
  unfold phaseLineContour contourJ
  change -(lineDirection / c) * (∫ u : ℝ, phase u) -
      (-(lineDirection / c) * (∫ u : ℝ, base u)) = _
  calc
    _ = -(lineDirection / c) *
        ((∫ u : ℝ, phase u) - (∫ u : ℝ, base u)) := by ring
    _ = -(lineDirection / c) *
        (∫ u : ℝ, phase u - base u) := by
      rw [← integral_sub hphase hbase]
    _ = -(lineDirection / c) *
        (∫ u : ℝ, c * weighted u) := by
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall hdiff)
    _ = -lineDirection * (∫ u : ℝ, weighted u) := by
      rw [integral_const_mul]
      dsimp [c]
      field_simp [hc]

/-- On every nonresonant branch, the weighted-contour identity has no
integrability side conditions: the actual cotangent kernel is integrable,
and its weighted integral is the finite Gaussian sum `-K_m`. -/
theorem phaseLineContour_sub_contourJ_eq_negK_of_branch
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (M : ℤ) (δ : ℝ)
    (hleft : (M : ℝ) < δ) (hright : δ < ((M + 1 : ℤ) : ℝ)) :
    phaseLineContour m (cotangentKernel m χ) (δ : ℂ) -
      contourJ m (cotangentKernel m χ) (δ : ℂ) =
        -gaussianFourierK m χ δ := by
  have hδ : δ ∉ Set.range (fun n : ℤ => (n : ℝ)) :=
    real_not_integer_of_between_consecutive_ints M δ hleft hright
  have hbase : Integrable (fun u : ℝ =>
      lineGaussian m u * cotangentKernel m χ
        ((δ : ℂ) + lineDirection * (u : ℂ))) :=
    cotangentKernel_line_integrand_integrable m hm χ δ hδ
  obtain ⟨hweighted, hK⟩ :=
    orientedCotangentKernelIntegral_eq_negK_of_branch
      m hm χ M δ hleft hright
  rw [phaseLineContour_sub_contourJ_eq_weightedIntegral
    m χ δ hbase hweighted]
  exact hK

/-- Combining the proved translation law of the concrete cotangent kernel
with the Fourier evaluation gives the shifted-contour identity on a branch.
The only character condition is periodicity modulo the conductor. -/
theorem fixedGaussianShiftContour_eq_phase_mul_J_sub_K_of_branch
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ)
    (hχ : ∀ n, χ (n + m) = χ n) (M : ℤ) (δ : ℝ)
    (hleft : (M : ℝ) < δ) (hright : δ < ((M + 1 : ℤ) : ℝ)) :
    fixedGaussianShiftContour m (cotangentKernel m χ) (δ : ℂ) (m : ℝ) =
      contourBranchPhase m (δ : ℂ) *
        (contourJ m (cotangentKernel m χ) (δ : ℂ) -
          gaussianFourierK m χ δ) := by
  rw [fixedGaussianShiftContour_at_m m hm (cotangentKernel m χ)
    (cotangentKernel_has_shift m hm χ hχ) (δ : ℂ)]
  have hphase := phaseLineContour_sub_contourJ_eq_negK_of_branch
    m hm χ M δ hleft hright
  linear_combination contourBranchPhase m (δ : ℂ) * hphase

/-- Algebraic assembly of Proposition 4.8 once the two contour inputs are
known: translation across the conductor strip gives `Jshift = J - R`, and
the phase-weighted minus original integral is `-K`. The former is the
remaining residue theorem; this lemma proves only their algebraic consequence. -/
theorem closedFormula_identity_of_contour_inputs
    (J R K ρ Jshift Jphase : ℂ)
    (htranslate : Jshift = J - R)
    (hphaseShift : Jshift = ρ * Jphase)
    (hweighted : Jphase - J = -K) :
    (1 - ρ) * J = R - ρ * K := by
  have hphase : Jphase = J - K := by linear_combination hweighted
  have hmain : J - R = ρ * (J - K) := by
    calc
      J - R = Jshift := by rw [htranslate]
      _ = ρ * Jphase := hphaseShift
      _ = ρ * (J - K) := by rw [hphase]
  linear_combination hmain

#print axioms gaussian_at_conductor_shift
#print axioms exp_cotangent_ratio_norm_le
#print axioms exp_cotangent_ratio_boundedOn_compact
#print axioms lineGaussian_mul_bounded_kernel_integrable
#print axioms fixedGaussianShiftIntegrand_at_m
#print axioms fixedGaussianShiftContour_at_m
#print axioms contourBranchPhase_eq_p_phase
#print axioms phaseLineContour_sub_contourJ_eq_weightedIntegral
#print axioms phaseLineContour_sub_contourJ_eq_negK_of_branch
#print axioms fixedGaussianShiftContour_eq_phase_mul_J_sub_K_of_branch
#print axioms closedFormula_identity_of_contour_inputs

end DirichletHeat.C0.ContourShiftAlgebra

end

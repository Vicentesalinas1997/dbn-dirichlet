import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Tactic
import C0.CotangentResidue

/-!
# Analytic regularization at the crossed poles

The Gaussian-weighted cotangent kernel has simple poles at the integers.
This file begins the global contour argument by constructing its holomorphic
regularization at each pole from the locally proved residue limit.  No global
contour-shift identity is assumed here.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology
open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.CotangentResidue

namespace DirichletHeat.C0.RegularizedCotangent

/-- The cotangent kernel has no pole away from the integer lattice. -/
theorem cotangentKernel_differentiableAt_of_not_int
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) {z : ℂ}
    (hz : z ∉ Set.range (fun n : ℤ => (n : ℂ))) :
    DifferentiableAt ℂ (cotangentKernel m χ) z := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hpi : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsine (k : ℕ) : Complex.sin
      ((Real.pi : ℂ) * ((z - (k : ℂ)) / (2 * (m : ℂ)))) ≠ 0 := by
    intro hzero
    obtain ⟨q, hq⟩ := Complex.sin_eq_zero_iff.mp hzero
    have hscaled : (z - (k : ℂ)) / (2 * (m : ℂ)) = (q : ℂ) := by
      apply (mul_left_cancel₀ hpi)
      calc
        (Real.pi : ℂ) * ((z - (k : ℂ)) / (2 * (m : ℂ))) =
            (q : ℂ) * (Real.pi : ℂ) := hq
        _ = (Real.pi : ℂ) * (q : ℂ) := by ring
    have hzint : z = ((k : ℤ) + 2 * (m : ℤ) * q : ℤ) := by
      have hmul := congrArg (fun w : ℂ => w * (2 * (m : ℂ))) hscaled
      have hden : (2 * (m : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hmC
      have hval : z = (k : ℂ) + (2 * (m : ℂ)) * (q : ℂ) := by
        calc
          z = (z - (k : ℂ)) + (k : ℂ) := by ring
          _ = ((q : ℂ) * (2 * (m : ℂ))) + (k : ℂ) := by
            rw [← hmul]
            field_simp [hden]
          _ = (k : ℂ) + (2 * (m : ℂ)) * (q : ℂ) := by ring
      push_cast at hval ⊢
      exact hval
    exact hz ⟨(k : ℤ) + 2 * (m : ℤ) * q, by simpa using hzint.symm⟩
  unfold cotangentKernel
  have hsum : DifferentiableAt ℂ (fun x : ℂ =>
      ∑ k ∈ Finset.Icc 1 (2 * m),
        χ k * quadraticPhase m k *
          Complex.cot ((Real.pi : ℂ) *
            ((x - (k : ℂ)) / (2 * (m : ℂ))))) z := by
    apply DifferentiableAt.fun_sum
    intro k hk
    have harg : DifferentiableAt ℂ (fun x : ℂ =>
        (Real.pi : ℂ) * ((x - (k : ℂ)) / (2 * (m : ℂ)))) z := by
      fun_prop
    have hcot : DifferentiableAt ℂ (fun x : ℂ =>
        Complex.cot ((Real.pi : ℂ) * ((x - (k : ℂ)) / (2 * (m : ℂ))))) z := by
      change DifferentiableAt ℂ (fun x : ℂ =>
        Complex.cos ((Real.pi : ℂ) * ((x - (k : ℂ)) / (2 * (m : ℂ)))) /
          Complex.sin ((Real.pi : ℂ) * ((x - (k : ℂ)) / (2 * (m : ℂ))))) z
      exact (Complex.differentiableAt_cos.comp z harg).div
        (Complex.differentiableAt_sin.comp z harg) (hsine k)
    fun_prop
  fun_prop

/-- The Gaussian-weighted kernel is differentiable off the integers. -/
theorem saddleGaussian_mul_kernel_differentiableAt_of_not_int
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ : ℝ) {z : ℂ}
    (hz : z ∉ Set.range (fun n : ℤ => (n : ℂ))) :
    DifferentiableAt ℂ
      (fun w => saddleGaussian m δ w * cotangentKernel m χ w) z := by
  exact (by
    have hG : DifferentiableAt ℂ (saddleGaussian m δ) z := by
      unfold saddleGaussian
      fun_prop
    exact hG.mul (cotangentKernel_differentiableAt_of_not_int m hm χ hz))

/-- Replacing the value of the Gaussian-weighted kernel at `n` by its residue
makes the product `(z-n) W(z)` continuous there. -/
theorem weightedKernel_product_continuousAt
    (m n : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (hn : 0 < n) (δ : ℝ) :
    ContinuousAt
      (Function.update
        (fun z : ℂ => (z - (n : ℂ)) *
          (saddleGaussian m δ z * cotangentKernel m
            (fun r => χ (r : ZMod m)) z))
        (n : ℂ) (incompleteResidueSummand m χ δ n)) (n : ℂ) := by
  have hlim := dirichletGaussianKernel_residue m n hm χ hn δ
  have hcont : Tendsto
      (fun z : ℂ => (z - (n : ℂ)) *
        (saddleGaussian m δ z * cotangentKernel m
          (fun r => χ (r : ZMod m)) z))
      (𝓝[≠] (n : ℂ)) (𝓝 (incompleteResidueSummand m χ δ n)) := hlim
  rw [continuousAt_update_same]
  exact hcont

/-- The regularized product `(z-n)W(z)`, with its residue value inserted at
the pole, is analytic at that pole. -/
theorem weightedKernel_product_analyticAt
    (m n : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (hn : 0 < n) (δ : ℝ) :
    AnalyticAt ℂ
      (Function.update
        (fun z : ℂ => (z - (n : ℂ)) *
          (saddleGaussian m δ z * cotangentKernel m
            (fun r => χ (r : ZMod m)) z))
        (n : ℂ) (incompleteResidueSummand m χ δ n)) (n : ℂ) := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · have hball : ∀ᶠ z : ℂ in 𝓝[≠] (n : ℂ), z ∈ Metric.ball (n : ℂ) (1 / 2) :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (n : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [self_mem_nhdsWithin, hball] with z hz_ne' hz
    have hz_ne : z ≠ (n : ℂ) := by simpa using hz_ne'
    have hz_int : z ∉ Set.range (fun q : ℤ => (q : ℂ)) := by
      rintro ⟨q, hq⟩
      have hdist : ‖(q : ℂ) - (n : ℂ)‖ < (1 / 2 : ℝ) := by
        simpa [dist_eq_norm, hq] using hz
      have hqne : q ≠ n := by
        intro heq
        apply hz_ne
        calc
          z = (q : ℂ) := hq.symm
          _ = (n : ℂ) := by exact_mod_cast heq
      have hnorm : ‖(q : ℂ) - (n : ℂ)‖ = |(q : ℝ) - (n : ℝ)| := by
        calc
          ‖(q : ℂ) - (n : ℂ)‖ = ‖((q - (n : ℤ) : ℤ) : ℂ)‖ := by
            congr 1; push_cast; ring
          _ = |((q - (n : ℤ) : ℤ) : ℝ)| := Complex.norm_intCast _
          _ = |(q : ℝ) - (n : ℝ)| := by norm_cast
      rw [hnorm] at hdist
      have hgap : (1 : ℝ) ≤ |(q : ℝ) - (n : ℝ)| := by
        have hgapZ : q - (n : ℤ) ≤ -1 ∨ 1 ≤ q - (n : ℤ) := by omega
        rcases hgapZ with hleft | hright
        · have hleftR : (q : ℝ) - (n : ℝ) ≤ -1 := by exact_mod_cast hleft
          rw [abs_of_nonpos (by linarith : (q : ℝ) - (n : ℝ) ≤ 0)]
          linarith
        · have hrightR : 1 ≤ (q : ℝ) - (n : ℝ) := by exact_mod_cast hright
          rw [abs_of_nonneg (by linarith : 0 ≤ (q : ℝ) - (n : ℝ))]
          linarith
      linarith
    have hdiff := saddleGaussian_mul_kernel_differentiableAt_of_not_int
      m hm (fun r => χ (r : ZMod m)) δ hz_int
    let f : ℂ → ℂ := fun w => (w - (n : ℂ)) *
      (saddleGaussian m δ w * cotangentKernel m
        (fun r => χ (r : ZMod m)) w)
    have hlocal : DifferentiableAt ℂ f z := by
      exact (differentiableAt_id.sub_const (n : ℂ)).mul hdiff
    have hEq : Function.update f (n : ℂ) (incompleteResidueSummand m χ δ n) =ᶠ[𝓝 z] f := by
      filter_upwards [isOpen_ne.mem_nhds hz_ne] with w hw
      exact Function.update_of_ne hw _ _
    change DifferentiableAt ℂ (Function.update f (n : ℂ)
      (incompleteResidueSummand m χ δ n)) z
    exact hlocal.congr_of_eventuallyEq hEq
  · exact weightedKernel_product_continuousAt m n hm χ hn δ

/-- The singular part can be subtracted from the weighted kernel and the
remainder extends analytically across the pole. This is the local form of the
residue theorem needed before applying Cauchy's theorem to a contour region. -/
theorem weightedKernel_sub_residue_analyticAt
    (m n : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (hn : 0 < n) (δ : ℝ) :
    AnalyticAt ℂ
      (dslope
        (Function.update
          (fun z : ℂ => (z - (n : ℂ)) *
            (saddleGaussian m δ z * cotangentKernel m
              (fun r => χ (r : ZMod m)) z))
          (n : ℂ) (incompleteResidueSummand m χ δ n))
        (n : ℂ)) (n : ℂ) := by
  let F : ℂ → ℂ := Function.update
    (fun z : ℂ => (z - (n : ℂ)) *
      (saddleGaussian m δ z * cotangentKernel m
        (fun r => χ (r : ZMod m)) z))
    (n : ℂ) (incompleteResidueSummand m χ δ n)
  have hF : AnalyticAt ℂ F (n : ℂ) :=
    weightedKernel_product_analyticAt m n hm χ hn δ
  have hdiff : ∀ᶠ z : ℂ in 𝓝[≠] (n : ℂ), DifferentiableAt ℂ F z := by
    have hdiff' : ∀ᶠ z : ℂ in 𝓝 (n : ℂ), DifferentiableAt ℂ F z :=
      hF.eventually_analyticAt.mono fun _ hz => hz.differentiableAt
    exact hdiff'.filter_mono nhdsWithin_le_nhds
  have hdiffSlope : ∀ᶠ z : ℂ in 𝓝[≠] (n : ℂ),
      DifferentiableAt ℂ (dslope F (n : ℂ)) z := by
    filter_upwards [self_mem_nhdsWithin, hdiff] with z hzn hFz
    exact (differentiableAt_dslope_of_ne hzn).mpr hFz
  have hcont : ContinuousAt (dslope F (n : ℂ)) (n : ℂ) :=
    continuousAt_dslope_same.mpr hF.differentiableAt
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    hdiffSlope hcont

/-- Away from the pole, the analytic continuation just constructed is exactly
the original kernel with its simple principal part removed. -/
theorem weightedKernel_sub_residue_eq_of_ne
    (m n : ℕ) (χ : DirichletCharacter ℂ m)
    (δ : ℝ) {z : ℂ} (hz : z ≠ (n : ℂ)) :
    dslope
        (Function.update
          (fun w : ℂ => (w - (n : ℂ)) *
            (saddleGaussian m δ w * cotangentKernel m
              (fun r => χ (r : ZMod m)) w))
          (n : ℂ) (incompleteResidueSummand m χ δ n))
        (n : ℂ) z =
      saddleGaussian m δ z * cotangentKernel m
        (fun r => χ (r : ZMod m)) z -
        incompleteResidueSummand m χ δ n / (z - (n : ℂ)) := by
  have hzn : z - (n : ℂ) ≠ 0 := sub_ne_zero.mpr hz
  rw [dslope_of_ne _ hz, slope_def_field]
  simp only [Function.update_of_ne hz, Function.update_self]
  field_simp [hzn]

#print axioms cotangentKernel_differentiableAt_of_not_int
#print axioms weightedKernel_product_analyticAt
#print axioms weightedKernel_sub_residue_analyticAt
#print axioms weightedKernel_sub_residue_eq_of_ne

end DirichletHeat.C0.RegularizedCotangent

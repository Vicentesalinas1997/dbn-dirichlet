import C0.FiniteContourIdentity
import C0.ResonantContinuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of the contour integral inside a fixed branch

On a closed subinterval strictly inside a branch, the saddle line stays a
positive distance from the integer poles near its real crossing. The Gaussian
tails are uniform in the crossing parameter. This gives the local continuity
needed to identify the resonant value of the contour integral with the limit
of the explicit quotient.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open Filter
open scoped Topology

namespace DirichletHeat.C0.BranchContinuity

open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.GaussianFourierSum
open DirichletHeat.C0.ContourShiftAlgebra
open DirichletHeat.C0.CotangentKernelShift
open DirichletHeat.C0.FiniteContourIdentity
open DirichletHeat.C0.ResonantContinuation

/-- A continuous nonvanishing denominator has a bounded exponential
cotangent quotient on a compact parameter set. -/
private theorem ratio_boundedOn_compact_param {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (q : ℝ × ℝ → ℂ) (hq : Continuous q)
    (hneq : ∀ x ∈ K, q x ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      ‖(q x + 1) / (1 - q x)‖ ≤ C := by
  have hnum : ContinuousOn (fun x : ℝ × ℝ => q x + 1) K :=
    hq.continuousOn.add continuousOn_const
  have hden : ContinuousOn (fun x : ℝ × ℝ => 1 - q x) K :=
    continuousOn_const.sub hq.continuousOn
  have hratio : ContinuousOn
      (fun x : ℝ × ℝ => (q x + 1) / (1 - q x)) K := by
    apply hnum.div hden
    intro x hx
    exact sub_ne_zero.mpr (Ne.symm (hneq x hx))
  have hnorm : ContinuousOn
      (fun x : ℝ × ℝ => ‖(q x + 1) / (1 - q x)‖) K :=
    continuous_norm.continuousOn.comp hratio (by intro x hx; exact Set.mem_univ _)
  obtain ⟨B, hB⟩ := bddAbove_def.mp (hK.bddAbove_image hnorm)
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x hx
  exact le_trans (hB _ (Set.mem_image_of_mem _ hx)) (le_max_left _ _)

/-- The exponential cotangent quotient is uniformly bounded when the real
crossing parameter ranges over a compact interval strictly inside one branch.
The bound is obtained from compactness on the middle of the line and Gaussian-
independent exponential estimates on its two tails. -/
private theorem saddle_exp_cotangent_ratio_bounded_on_branch
    (m : ℕ) (hm : 0 < m) (M : ℤ) (lo hi : ℝ)
    (hlo : (M : ℝ) < lo) (hhi : hi < ((M + 1 : ℤ) : ℝ))
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Icc lo hi, ∀ u : ℝ,
      ‖(saddleExponential m ((δ : ℂ) + lineDirection * (u : ℂ)) k + 1) /
          (1 - saddleExponential m ((δ : ℂ) + lineDirection * (u : ℂ)) k)‖ ≤ C := by
  let q : ℝ × ℝ → ℂ := fun p =>
    saddleExponential m ((p.1 : ℂ) + lineDirection * (p.2 : ℂ)) k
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
  have hqnorm : ∀ δ u,
      ‖q (δ, u)‖ = Real.exp (-α * u) := by
    intro δ u
    rw [saddleExponential_norm_on_line m δ u k]
    congr 1
    dsimp [α]
    ring
  have hnotInt : ∀ δ ∈ Set.Icc lo hi,
      δ ∉ Set.range (fun n : ℤ => (n : ℝ)) := by
    intro δ hδ
    exact real_not_integer_of_between_consecutive_ints M δ
      (lt_of_lt_of_le hlo hδ.1) (lt_of_le_of_lt hδ.2 hhi)
  have hneq : ∀ p ∈ (Set.Icc lo hi ×ˢ Set.Icc (-1 : ℝ) 1), q p ≠ 1 := by
    intro p hp
    exact saddleLine_noPole_of_not_int m hm p.1 (hnotInt p.1 hp.1) p.2 k
  obtain ⟨C₀, hC₀, hcompact⟩ :=
    ratio_boundedOn_compact_param
      (hK := isCompact_Icc.prod isCompact_Icc) q hqcont hneq
  refine ⟨max C₀ ((1 + r) / (1 - r)), ?_, ?_⟩
  · exact le_max_of_le_left hC₀
  · intro δ hδ u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · exact le_trans (hcompact (δ, u) ⟨hδ, hu⟩) (le_max_left _ _)
    · have hleft : u ≤ -1 ∨ 1 ≤ u := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hu
        rcases hu with h | h
        · left
          linarith
        · right
          linarith
      rcases hleft with hleft | hright
      · have hqne : q (δ, u) ≠ 0 := by
          dsimp [q, saddleExponential]
          exact Complex.exp_ne_zero _
        have hqinvle : ‖(q (δ, u))⁻¹‖ ≤ r := by
          rw [norm_inv, hqnorm]
          rw [show -α * u = -(α * u) by ring, Real.exp_neg, inv_inv]
          dsimp [r]
          apply Real.exp_le_exp.mpr
          nlinarith [hα, hleft]
        have hq1 : q (δ, u) ≠ 1 :=
          saddleLine_noPole_of_not_int m hm δ (hnotInt δ hδ) u k
        have hquotinv :
            (q (δ, u) + 1) / (1 - q (δ, u)) =
              -(((q (δ, u))⁻¹ + 1) / (1 - (q (δ, u))⁻¹)) := by
          field_simp [hqne, hq1]
          ring_nf
        have hqinv_norm : ‖(q (δ, u))⁻¹‖ ≤ r := hqinvle
        have hquot := exp_cotangent_ratio_norm_le (q (δ, u))⁻¹ r hqinv_norm hr1
        rw [hquotinv, norm_neg]
        exact le_trans hquot (le_max_right _ _)
      · have hqle : ‖q (δ, u)‖ ≤ r := by
          rw [hqnorm]
          dsimp [r]
          apply Real.exp_le_exp.mpr
          nlinarith [hα, hright]
        have hquot := exp_cotangent_ratio_norm_le (q (δ, u)) r hqle hr1
        exact le_trans hquot (le_max_right _ _)

/-- The concrete cotangent kernel is uniformly bounded on all saddle lines
whose real crossing belongs to a compact interval inside a fixed branch. -/
private theorem cotangentKernel_norm_bounded_on_branch_interval
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (M : ℤ) (lo hi : ℝ)
    (hlo : (M : ℝ) < lo) (hhi : hi < ((M + 1 : ℤ) : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Icc lo hi, ∀ u : ℝ,
      ‖cotangentKernel m χ ((δ : ℂ) + lineDirection * (u : ℂ))‖ ≤ C := by
  classical
  let F := Finset.Icc 1 (2 * m)
  let Cq : ℕ → ℝ := fun k => Classical.choose
    (saddle_exp_cotangent_ratio_bounded_on_branch m hm M lo hi hlo hhi k)
  have hCq_nonneg : ∀ k, 0 ≤ Cq k := by
    intro k
    exact (Classical.choose_spec
      (saddle_exp_cotangent_ratio_bounded_on_branch m hm M lo hi hlo hhi k)).1
  have hCq_bound : ∀ k δ, δ ∈ Set.Icc lo hi → ∀ u : ℝ,
      ‖(saddleExponential m ((δ : ℂ) + lineDirection * (u : ℂ)) k + 1) /
          (1 - saddleExponential m ((δ : ℂ) + lineDirection * (u : ℂ)) k)‖ ≤ Cq k := by
    intro k δ hδ u
    exact (Classical.choose_spec
      (saddle_exp_cotangent_ratio_bounded_on_branch m hm M lo hi hlo hhi k)).2 δ hδ u
  let c : ℝ := Real.pi / (2 * (m : ℝ))
  let B : ℝ := c * ∑ k ∈ F, ‖χ k‖ * Cq k
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    apply mul_nonneg hc
    apply Finset.sum_nonneg
    intro k hk
    exact mul_nonneg (norm_nonneg _) (hCq_nonneg k)
  refine ⟨B, hB, ?_⟩
  intro δ hδ u
  let x : ℂ := (δ : ℂ) + lineDirection * (u : ℂ)
  have hnoPole : ∀ k ∈ F, saddleExponential m x k ≠ 1 := by
    intro k hk
    dsimp [x]
    exact saddleLine_noPole_of_not_int m hm δ
      (real_not_integer_of_between_consecutive_ints M δ
        (lt_of_lt_of_le hlo hδ.1) (lt_of_le_of_lt hδ.2 hhi)) u k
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
          ‖saddleExponential m x k - 1‖ := by simp
      _ = ‖saddleExponential m x k + 1‖ /
          ‖1 - saddleExponential m x k‖ := by rw [hden]
      _ = ‖(saddleExponential m x k + 1) /
          (1 - saddleExponential m x k)‖ := by rw [Complex.norm_div]
      _ ≤ Cq k := by simpa [x] using hCq_bound k δ hδ u
  have hterm : ∀ k ∈ F,
      ‖χ k * quadraticPhase m k *
          (Complex.I * (saddleExponential m x k + 1) /
            (saddleExponential m x k - 1))‖ ≤ ‖χ k‖ * Cq k := by
    intro k hk
    calc
      _ = ‖χ k‖ *
          ‖Complex.I * (saddleExponential m x k + 1) /
            (saddleExponential m x k - 1)‖ := by simp [hphase k]
      _ ≤ ‖χ k‖ * Cq k := mul_le_mul_of_nonneg_left (hratio k hk) (norm_nonneg _)
  have hsum :
      ‖∑ k ∈ F, χ k * quadraticPhase m k *
          (Complex.I * (saddleExponential m x k + 1) /
            (saddleExponential m x k - 1))‖ ≤ ∑ k ∈ F, ‖χ k‖ * Cq k := by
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
  rw [hfactor, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  dsimp [B]
  exact mul_le_mul_of_nonneg_left hsum hc

/-- The actual contour integral is continuous in its real saddle parameter
at every point strictly inside a fixed branch. The proof uses dominated
convergence with a bound uniform on a small closed interval around that
point; hence no continuity assumption on the contour integral is supplied. -/
theorem contourJ_continuousAt_on_branch
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ₀ : ℝ) (hδ₀ : (M : ℝ) < δ₀) (hδ₁ : δ₀ < (M : ℝ) + 1) :
    ContinuousAt
      (fun δ : ℝ => contourJ m
        (cotangentKernel m (fun n => χ (n : ZMod m))) (δ : ℂ)) δ₀ := by
  let Mz : ℤ := M
  let lo : ℝ := ((M : ℝ) + δ₀) / 2
  let hi : ℝ := (δ₀ + (M : ℝ) + 1) / 2
  have hlo0 : (M : ℝ) < lo := by dsimp [lo]; linarith
  have hδlo : lo < δ₀ := by dsimp [lo]; linarith
  have hδhi : δ₀ < hi := by dsimp [hi]; linarith
  have hhi0 : hi < (M : ℝ) + 1 := by dsimp [hi]; linarith
  have hlo : (Mz : ℝ) < lo := by simpa [Mz] using hlo0
  have hhi : hi < ((Mz + 1 : ℤ) : ℝ) := by simpa [Mz] using hhi0
  have hnear : ∀ᶠ δ : ℝ in 𝓝 δ₀, δ ∈ Set.Icc lo hi := by
    have hopen : IsOpen (Set.Ioo lo hi) := isOpen_Ioo
    have hmem : δ₀ ∈ Set.Ioo lo hi := ⟨hδlo, hδhi⟩
    filter_upwards [hopen.mem_nhds hmem] with δ hδ
    exact ⟨le_of_lt hδ.1, le_of_lt hδ.2⟩
  obtain ⟨C, hC, hkernel⟩ :=
    cotangentKernel_norm_bounded_on_branch_interval m hm
      (fun n => χ (n : ZMod m)) Mz lo hi hlo hhi
  let q : ℝ := 2 * Real.pi / (m : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  let bound : ℝ → ℝ := fun u => C * Real.exp (-q * u ^ 2)
  have hbound_int : Integrable bound := by
    exact (integrable_exp_neg_mul_sq hq).const_mul C
  let F : ℝ → ℝ → ℂ := fun δ u => lineGaussian m u *
    cotangentKernel m (fun n => χ (n : ZMod m))
      ((δ : ℂ) + lineDirection * (u : ℂ))
  have hmeas : ∀ᶠ δ : ℝ in 𝓝 δ₀, AEStronglyMeasurable (F δ) := by
    filter_upwards [hnear] with δ hδ
    have hnotInt : δ ∉ Set.range (fun n : ℤ => (n : ℝ)) := by
      exact real_not_integer_of_between_consecutive_ints Mz δ
        (lt_of_lt_of_le hlo hδ.1) (lt_of_le_of_lt hδ.2 hhi)
    exact (cotangentKernel_line_integrand_integrable m hm
      (fun n => χ (n : ZMod m)) δ hnotInt).aestronglyMeasurable
  have hnorm : ∀ᶠ δ : ℝ in 𝓝 δ₀, ∀ᵐ u : ℝ,
      ‖F δ u‖ ≤ bound u := by
    filter_upwards [hnear] with δ hδ
    refine ae_of_all _ fun u => ?_
    have hK := hkernel δ hδ u
    have hG := lineGaussian_eq_real_gaussian m hm u
    change ‖lineGaussian m u * cotangentKernel m
      (fun n => χ (n : ZMod m)) ((δ : ℂ) + lineDirection * (u : ℂ))‖ ≤ bound u
    rw [hG]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)]
    calc
      Real.exp (-q * u ^ 2) *
          ‖cotangentKernel m (fun n => χ (n : ZMod m))
            ((δ : ℂ) + lineDirection * (u : ℂ))‖
        ≤ Real.exp (-q * u ^ 2) * C :=
          mul_le_mul_of_nonneg_left hK (Real.exp_nonneg _)
      _ = bound u := by simp [bound, mul_comm]
  have hpoint : ∀ u : ℝ, ContinuousAt (fun δ : ℝ => F δ u) δ₀ := by
    intro u
    let x : ℝ → ℂ := fun δ => (δ : ℂ) + lineDirection * (u : ℂ)
    have hx : Continuous x := by fun_prop
    have hnoPole : ∀ k ∈ Finset.Icc 1 (2 * m),
        saddleExponential m (x δ₀) k ≠ 1 := by
      intro k hk
      dsimp [x]
      exact saddleLine_noPole_of_not_int m hm δ₀
        (real_not_integer_of_between_consecutive_ints Mz δ₀
          (by simpa [Mz] using hδ₀) (by simpa [Mz] using hδ₁)) u k
    have hqcont : ∀ k, Continuous fun δ : ℝ => saddleExponential m (x δ) k := by
      intro k
      dsimp [x]
      unfold saddleExponential
      fun_prop
    have hsum_at : ContinuousAt (fun δ : ℝ =>
        ∑ k ∈ Finset.Icc 1 (2 * m), χ (k : ZMod m) * quadraticPhase m k *
          (Complex.I * (saddleExponential m (x δ) k + 1) /
            (saddleExponential m (x δ) k - 1))) δ₀ := by
      simp only [ContinuousAt]
      apply tendsto_finsetSum
      intro k hk
      have hq0 := hnoPole k hk
      have hnum : ContinuousAt (fun δ : ℝ =>
          Complex.I * (saddleExponential m (x δ) k + 1)) δ₀ := by
        exact continuousAt_const.mul ((hqcont k).continuousAt.add continuousAt_const)
      have hden : ContinuousAt (fun δ : ℝ =>
          saddleExponential m (x δ) k - 1) δ₀ :=
        (hqcont k).continuousAt.sub continuousAt_const
      have hquot : ContinuousAt (fun δ : ℝ =>
          Complex.I * (saddleExponential m (x δ) k + 1) /
            (saddleExponential m (x δ) k - 1)) δ₀ :=
        hnum.div hden (sub_ne_zero.mpr hq0)
      exact (continuousAt_const.mul continuousAt_const).mul hquot
    have hexp_cont : ContinuousAt
        (fun δ : ℝ => exponentialCotangentKernel m
          (fun n => χ (n : ZMod m)) (x δ)) δ₀ := by
      unfold exponentialCotangentKernel
      exact continuousAt_const.mul hsum_at
    have heq : ∀ᶠ δ : ℝ in 𝓝 δ₀,
        F δ u = lineGaussian m u * exponentialCotangentKernel m
          (fun n => χ (n : ZMod m)) (x δ) := by
      filter_upwards [hnear] with δ hδ
      have hnotInt : δ ∉ Set.range (fun n : ℤ => (n : ℝ)) := by
        exact real_not_integer_of_between_consecutive_ints Mz δ
          (lt_of_lt_of_le hlo hδ.1) (lt_of_le_of_lt hδ.2 hhi)
      have hnp : ∀ k ∈ Finset.Icc 1 (2 * m),
          saddleExponential m (x δ) k ≠ 1 := by
        intro k hk
        exact saddleLine_noPole_of_not_int m hm δ hnotInt u k
      change lineGaussian m u * cotangentKernel m
        (fun n => χ (n : ZMod m)) (x δ) = _
      rw [cotangentKernel_eq_exponential m hm
        (fun n => χ (n : ZMod m)) (x δ) hnp]
    have hcont_exp : ContinuousAt
        (fun δ : ℝ => lineGaussian m u * exponentialCotangentKernel m
          (fun n => χ (n : ZMod m)) (x δ)) δ₀ :=
      continuousAt_const.mul hexp_cont
    have heq' : (fun δ : ℝ => lineGaussian m u * exponentialCotangentKernel m
        (fun n => χ (n : ZMod m)) (x δ)) =ᶠ[𝓝 δ₀] fun δ => F δ u := by
      filter_upwards [heq] with δ hδ
      exact hδ.symm
    exact hcont_exp.congr heq'
  have hcont_integral : Tendsto (fun δ : ℝ => ∫ u : ℝ, F δ u)
      (𝓝 δ₀) (𝓝 (∫ u : ℝ, F δ₀ u)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := 𝓝 δ₀) (F := F) (f := F δ₀) bound
      hmeas hnorm hbound_int (ae_of_all _ fun u => (hpoint u).tendsto)
  have hdef : (fun δ : ℝ => contourJ m
      (cotangentKernel m (fun n => χ (n : ZMod m))) (δ : ℂ)) =
      fun δ => -(lineDirection / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ u : ℝ, F δ u := by
    funext δ
    simp [contourJ, F]
  change ContinuousAt (fun δ : ℝ =>
    -(lineDirection / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∫ u : ℝ, F δ u) δ₀
  exact continuousAt_const.mul hcont_integral

/-- At a resonance strictly inside a fixed branch, the value of the
contour integral is the limit of the explicit closed-form quotient. -/
theorem contourJ_eq_resonant_derivative_quotient
    (m M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (δ₀ : ℝ) (hδ₀ : (M : ℝ) < δ₀) (hδ₁ : δ₀ < (M : ℝ) + 1)
    (hρ : contourBranchPhase m (δ₀ : ℂ) = 1) :
    contourJ m (cotangentKernel m (fun n => χ (n : ZMod m))) (δ₀ : ℂ) =
      deriv (closedNumeratorExt m M χ) (δ₀ : ℂ) /
        (4 * (Real.pi : ℂ) * Complex.I) := by
  let Q : ℂ → ℂ := fun z =>
    closedNumeratorExt m M χ z / closedDenominatorExt m z
  have hlim := closedFormula_tendsto_at_resonance m M hm χ δ₀ hδ₀ hδ₁ hρ
  have hcontJ := contourJ_continuousAt_on_branch m M hm χ δ₀ hδ₀ hδ₁
  have hquot : ∀ᶠ δ : ℝ in 𝓝[≠] δ₀,
      contourJ m (cotangentKernel m (fun n => χ (n : ZMod m))) (δ : ℂ) =
        Q (δ : ℂ) := by
    let lo : ℝ := ((M : ℝ) + δ₀) / 2
    let hi : ℝ := (δ₀ + (M : ℝ) + 1) / 2
    have hlo : (M : ℝ) < lo := by dsimp [lo]; linarith
    have hδlo : lo < δ₀ := by dsimp [lo]; linarith
    have hδhi : δ₀ < hi := by dsimp [hi]; linarith
    have hhi : hi < (M : ℝ) + 1 := by dsimp [hi]; linarith
    have hbox : ∀ᶠ δ : ℝ in 𝓝[≠] δ₀, δ ∈ Set.Icc lo hi := by
      have hopen : IsOpen (Set.Ioo lo hi) := isOpen_Ioo
      have hmem : δ₀ ∈ Set.Ioo lo hi := ⟨hδlo, hδhi⟩
      have hIoo : Set.Ioo lo hi ∈ 𝓝 δ₀ := hopen.mem_nhds hmem
      have hIoo' : Set.Ioo lo hi ∈ 𝓝[≠] δ₀ :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds hIoo
      filter_upwards [hIoo'] with δ hδ
      exact ⟨le_of_lt hδ.1, le_of_lt hδ.2⟩
    filter_upwards [self_mem_nhdsWithin, hbox] with δ hδne hδbox
    have hδne : (δ : ℂ) ≠ (δ₀ : ℂ) := by
      intro heq
      apply hδne
      exact_mod_cast congrArg Complex.re heq
    have hclose : |δ - δ₀| < 1 / 2 := by
      rw [abs_lt]
      have hlowhalf : δ₀ - lo < 1 / 2 := by dsimp [lo]; linarith [hδ₁]
      have hhighhalf : hi - δ₀ < 1 / 2 := by dsimp [hi]; linarith [hδ₀]
      constructor <;> linarith [hδbox.1, hδbox.2, hlowhalf, hhighhalf]
    have hρδ : contourBranchPhase m (δ : ℂ) ≠ 1 := by
      intro h
      have hphase_eq : contourBranchPhase m (δ : ℂ) =
          contourBranchPhase m (δ₀ : ℂ) := by rw [h, hρ]
      have hphase_inj := contourBranchPhase_eq_of_real_close m δ δ₀
        hphase_eq hclose
      exact hδne (congrArg (fun x : ℝ => (x : ℂ)) hphase_inj)
    have hformula := proposition48_closed_formula_of_branch m M hm χ δ
      (lt_of_lt_of_le hlo hδbox.1)
      (lt_of_le_of_lt hδbox.2 hhi) hρδ
    rw [← closedNumeratorExt_at_real m M χ δ] at hformula
    simpa [Q, closedDenominatorExt] using hformula
  have hQlim : Tendsto (fun δ : ℝ => Q (δ : ℂ)) (𝓝[≠] δ₀)
      (𝓝 (deriv (closedNumeratorExt m M χ) (δ₀ : ℂ) /
        (4 * (Real.pi : ℂ) * Complex.I))) := by
    exact hlim.comp (by
      have hcont : ContinuousAt (fun δ : ℝ => (δ : ℂ)) δ₀ := by fun_prop
      have hne : ∀ᶠ δ : ℝ in 𝓝[≠] δ₀, (δ : ℂ) ≠ (δ₀ : ℂ) := by
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact_mod_cast hδ
      exact (tendsto_nhdsWithin_iff).2 ⟨
        hcont.tendsto.mono_left nhdsWithin_le_nhds, hne⟩)
  have hJlim : Tendsto (fun δ : ℝ =>
      contourJ m (cotangentKernel m (fun n => χ (n : ZMod m))) (δ : ℂ))
      (𝓝[≠] δ₀)
      (𝓝 (contourJ m (cotangentKernel m (fun n => χ (n : ZMod m)))
        (δ₀ : ℂ))) := by
    exact hcontJ.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_eq := hJlim.congr' hquot
  have huniq := tendsto_nhds_unique hlim_eq hQlim
  simpa using huniq

/-- The fixed-branch value of the leading coefficient at a resonance is the
analytic continuation of its closed quotient, with the normalization from
Lemma 4.7 included. -/
theorem leadingC0_eq_resonant_derivative_quotient
    (m N M : ℕ) (hm : 0 < m) (χ : DirichletCharacter ℂ m)
    (p δ₀ : ℝ) (hδ₀ : (M : ℝ) < δ₀) (hδ₁ : δ₀ < (M : ℝ) + 1)
    (hparam : saddleDelta m N p = (δ₀ : ℂ))
    (hρ : contourBranchPhase m (δ₀ : ℂ) = 1) :
    leadingC0 m N (cotangentKernel m (fun n => χ (n : ZMod m))) p =
      Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
        (deriv (closedNumeratorExt m M χ) (δ₀ : ℂ) /
          (4 * (Real.pi : ℂ) * Complex.I)) := by
  rw [leadingC0, hparam,
    contourJ_eq_resonant_derivative_quotient m M hm χ δ₀ hδ₀ hδ₁ hρ]

#print axioms contourJ_continuousAt_on_branch
#print axioms contourJ_eq_resonant_derivative_quotient
#print axioms leadingC0_eq_resonant_derivative_quotient

end DirichletHeat.C0.BranchContinuity

end

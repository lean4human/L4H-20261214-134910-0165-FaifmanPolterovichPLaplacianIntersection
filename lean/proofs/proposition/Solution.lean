import Target

open MeasureTheory Set FaifmanPolterovichQuestion42First Function
open scoped ContDiff

-- At p = 4, radial integration by parts gives a quadratic lower bound on cubes.
variable {n : ℕ} {u : Space n → ℝ}

theorem parts (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) (i : Fin n) :
    (∫ x, x i * (fderiv ℝ (fun y => u y ^ 4) x (EuclideanSpace.single i 1)) ∂volume) =
      -∫ x, u x ^ 4 ∂volume := by
  let f : Space n →L[ℝ] ℝ := EuclideanSpace.proj i
  let g := fun x => u x ^ 4
  let v : Space n := EuclideanSpace.single i 1
  have hg : ContDiff ℝ ∞ g := hu.pow 4
  have hgc : HasCompactSupport g := hs.comp_left (g := fun r : ℝ => r^4) (by simp)
  have df (x : Space n) : fderiv ℝ f x v = 1 := by
    rw [f.hasFDerivAt.fderiv]
    simp [f,v]
  have h₁ : Integrable (fun x => fderiv ℝ f x v * g x) volume := by
    simp_rw [df,one_mul]
    exact hg.continuous.integrable_of_hasCompactSupport hgc
  have h₂ : Integrable (fun x => f x * fderiv ℝ g x v) volume := by
    have h' : HasCompactSupport (fun x => fderiv ℝ g x v) :=
      (hgc.fderiv ℝ).comp_left (g := fun z : Space n →L[ℝ] ℝ => z v) (by simp)
    exact (f.continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport h'.mul_left
  have h₃ : Integrable (fun x => f x * g x) volume :=
    (f.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
    (fun x _ => f.differentiableAt) (fun x _ => hg.differentiable (by simp) x)
  simp_rw [df,one_mul] at hi
  exact hi

theorem radial (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    (∫ x, fderiv ℝ (fun y => u y ^ 4) x x ∂volume) = -(n : ℝ) * ∫ x, u x ^ 4 ∂volume := by
  let g := fun x => u x ^ 4
  let e : Fin n → Space n := fun i => EuclideanSpace.single i 1
  have hg : ContDiff ℝ ∞ g := hu.pow 4
  have hgc : HasCompactSupport g := hs.comp_left (g := fun r : ℝ => r^4) (by simp)
  have hi (i : Fin n) : Integrable (fun x : Space n => x i * fderiv ℝ g x (e i)) volume := by
    have h' : HasCompactSupport (fun x => fderiv ℝ g x (e i)) :=
      (hgc.fderiv ℝ).comp_left (g := fun z : Space n →L[ℝ] ℝ => z (e i)) (by simp)
    exact ((EuclideanSpace.proj i).continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport h'.mul_left
  have decomp (x : Space n) : fderiv ℝ g x x = ∑ i, x i * fderiv ℝ g x (e i) := by
    have hd : (∑ i, x i • e i) = x := by
      ext j
      simp [e, Pi.single_apply]
    calc
      _ = fderiv ℝ g x (∑ i, x i • e i) := by rw [hd]
      _ = _ := by simp [map_sum, map_smul]
  change (∫ x, fderiv ℝ g x x ∂volume) = _
  simp_rw [decomp]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [show ∀ i, (∫ x : Space n, x i * fderiv ℝ g x (e i) ∂volume) =
      -∫ x, u x ^ 4 ∂volume from parts hu hs]
  simp

private lemma young4 (a b : ℝ) :
    4 * a ^ 3 * b ≤ 3 * a ^ 4 + b ^ 4 := by
  have h : 0 ≤ (a - b)^2 * ((a + b)^2 + 2*a^2) := by positivity
  linarith only [h]

theorem point_lower (hu : ContDiff ℝ ∞ u) (x : Space n)
    (hx : u x ≠ 0 → ‖x‖ ^ 2 ≤ (n : ℝ)) :
    -(4 * (n : ℝ)) * (fderiv ℝ (fun y => u y ^ 4) x x) ≤
      3 * (n : ℝ)^2 * u x ^ 4 + 256 * ‖fderiv ℝ u x‖ ^ 4 := by
  rw [(((hu.differentiable (by simp)) x).hasFDerivAt.pow 4).fderiv]
  simp only [nsmul_eq_mul, smul_apply, smul_eq_mul]
  by_cases hz : u x = 0
  · simp [hz]
  have hs : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hl : ‖x‖ ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (hx hz)
  have hb : |fderiv ℝ u x x| ≤ ‖fderiv ℝ u x‖ * Real.sqrt n := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ u x).le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
  calc
    _ ≤ |-(4 * (n : ℝ)) * ((↑(4 : ℕ) * u x ^ (4 - 1)) * fderiv ℝ u x x)| := le_abs_self _
    _ ≤ 4 * (n : ℝ) * ((4 * |u x| ^ 3) * (‖fderiv ℝ u x‖ * Real.sqrt n)) := by
      norm_num [abs_mul,abs_pow]
      gcongr
    _ = 4 * (Real.sqrt n * |u x|)^3 * (4 * ‖fderiv ℝ u x‖) := by
      linear_combination -16 * |u x|^3 * ‖fderiv ℝ u x‖ * Real.sqrt n * hs
    _ ≤ _ := by
      have h := young4 (Real.sqrt n * |u x|) (4 * ‖fderiv ℝ u x‖)
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, mul_pow _ _ 2, hs, sq_abs] at h
      exact h.trans_eq (by ring)

theorem mass_four {K : Set (Space n)} (hs : tsupport u ⊆ interior K) :
    mass 4 K u = ∫ x, u x ^ 4 ∂volume := by
  unfold mass
  change (∫ x in interior K, |u x| ^ (4 : ℝ) ∂volume) = _
  simp_rw [Real.rpow_ofNat, show (4 : ℕ) = 2*2 from rfl, pow_mul, sq_abs]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : u x = 0 := notMem_support.mp fun h => hx (hs (subset_tsupport _ h))
  simp [hz]

theorem energy_four {K : Set (Space n)} (hs : tsupport u ⊆ interior K) :
    energy 4 K u = ∫ x, ‖fderiv ℝ u x‖ ^ 4 ∂volume := by
  unfold energy
  change (∫ x in interior K, ‖fderiv ℝ u x‖ ^ (4 : ℝ) ∂volume) = _
  simp_rw [Real.rpow_ofNat]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : fderiv ℝ u x = 0 := notMem_support.mp fun h =>
    hx (hs (support_fderiv_subset ℝ h))
  simp [hz]

private theorem compare_integral {a b c : Space n → ℝ}
    (ha : Integrable a volume) (hb : Integrable b volume) (hc : Integrable c volume)
    (h : ∀ x, -(4 * (n : ℝ)) * a x ≤ 3 * (n : ℝ)^2 * b x + 256 * c x)
    (he : (∫ x, a x ∂volume) = -(n : ℝ) * ∫ x, b x ∂volume) :
    (n : ℝ)^2 * (∫ x, b x ∂volume) ≤ 256 * ∫ x, c x ∂volume := by
  have h' := integral_mono (ha.const_mul (-(4 * (n : ℝ))))
    ((hb.const_mul (3 * (n : ℝ)^2)).add (hc.const_mul 256)) h
  simp only [Pi.add_apply] at h'
  rw [integral_add (hb.const_mul _) (hc.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, he] at h'
  linarith only [h']

theorem radial_integrable {g : Space n → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Integrable (fun x => fderiv ℝ g x x) volume := by
  have ht : HasCompactSupport (fun x => fderiv ℝ g x x) := by
    refine (hgc.fderiv ℝ).of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro x h hz
    exact h (by change fderiv ℝ g x = 0 at hz; simp [hz])
  exact ((hg.continuous_fderiv (by simp)).clm_apply continuous_id).integrable_of_hasCompactSupport ht

theorem grad_integrable (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    Integrable (fun x => ‖fderiv ℝ u x‖ ^ 4) volume := by
  have hc : Continuous (fun x => ‖fderiv ℝ u x‖ ^ 4) :=
    (hu.continuous_fderiv (by simp)).norm.pow 4
  exact hc.integrable_of_hasCompactSupport
    ((hs.fderiv ℝ).comp_left (g := fun z : Space n →L[ℝ] ℝ => ‖z‖^4) (by simp))

theorem lower_integral (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    (hx : ∀ x, u x ≠ 0 → ‖x‖^2 ≤ (n : ℝ)) :
    (n : ℝ)^2 * (∫ x, u x ^ 4 ∂volume) ≤ 256 * ∫ x, ‖fderiv ℝ u x‖ ^ 4 ∂volume := by
  let g := fun x => u x ^ 4
  have hg : ContDiff ℝ ∞ g := hu.pow 4
  have hgc : HasCompactSupport g := hs.comp_left (g := fun r : ℝ => r^4) (by simp)
  have hi := radial_integrable hg hgc
  have hm : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hgc
  exact compare_integral (a := fun x => fderiv ℝ g x x) (b := g)
    (c := fun x => ‖fderiv ℝ u x‖ ^ 4) hi hm (grad_integrable hu hs)
    (fun x => point_lower hu x (hx x)) (radial hu hs)

open Finset

-- Each positive coordinate weight is the reciprocal of a half-width.
def rect (a : Fin n → ℝ) : Set (Space n) :=
  {x | ∀ i, |a i * x i| ≤ 1}

theorem rect_interior {a : Fin n → ℝ} {x : Space n} (h : ∀ i, |a i * x i| < 1) :
    x ∈ interior (rect a) := by
  let U := fun i => {y : Space n | |a i * y i| < 1}
  have ho : IsOpen (⋂ i, U i) := by
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt (continuous_const.mul (EuclideanSpace.proj i).continuous).abs continuous_const
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ho.mem_nhds (mem_iInter.mpr h))
    (fun _ hy i => (show _ < _ from mem_iInter.mp hy i).le))

theorem rect_compact {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    IsCompact (rect a) := by
  have hcl : IsClosed (rect a) := by
    rw [show rect a = ⋂ i, {y : Space n | |a i * y i| ≤ 1} by ext; simp [rect]]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_const.mul (EuclideanSpace.proj i).continuous).abs continuous_const
  apply (isCompact_closedBall (0 : Space n) (Real.sqrt (∑ i, ((a i)⁻¹)^2))).of_isClosed_subset hcl
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.norm_sq_eq]
  apply sum_le_sum
  intro i _
  have hi := hx i
  rw [abs_mul, abs_of_pos (ha i),mul_comm] at hi
  rw [Real.norm_eq_abs]
  have he := (le_div_iff₀ (ha i)).mpr hi
  rw [one_div] at he
  exact pow_le_pow_left₀ (abs_nonneg _) he 2

theorem rect_body {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    IsOriginSymmetricConvexBody (rect a) := by
  refine ⟨?_,rect_compact ha,⟨0,rect_interior (by simp)⟩,?_⟩
  · intro x hx y hy c d hc hd he i
    change |a i * (c * x i + d * y i)| ≤ 1
    rw [show a i * (c * x i + d * y i) = c * (a i * x i) + d * (a i * y i) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul c, abs_mul d, abs_of_nonneg hc, abs_of_nonneg hd]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) hc)
      (mul_le_mul_of_nonneg_left (hy i) hd)).trans_eq (by simpa using he)
  · intro x hx i
    simpa using hx i

open Finset

-- Each coordinate uses the same test with the corresponding change of scale.
noncomputable def trial (a : Fin n → ℝ) (f : ℝ → ℝ) (x : Space n) : ℝ :=
  ∏ i, f (a i * x i)

noncomputable def partialTrial (a : Fin n → ℝ) (f : ℝ → ℝ) (i : Fin n) (x : Space n) : ℝ :=
  deriv f (a i * x i) * ∏ j ∈ univ.erase i, f (a j * x j)

theorem tensor_integral (a : Fin n → ℝ) (F : Fin n → ℝ → ℝ) :
    (∫ x : Space n, (∏ i, F i (a i * x i)) ∂volume) =
    ∏ i, (|(a i)⁻¹| * ∫ t, F i t ∂volume) := by
  let H := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp
    H.measurableEmbedding (fun x : Fin n → ℝ => ∏ i, F i (a i * x i))
  refine he.trans ?_
  rw [show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    integral_fintype_prod_eq_prod (fun i t => F i (a i * t))]
  apply prod_congr rfl
  intro i _
  simpa [smul_eq_mul] using Measure.integral_comp_smul volume (F i) (a i)

theorem trial_mass (a : Fin n → ℝ) (f : ℝ → ℝ) :
    (∫ x, (trial a f x)^4 ∂volume) =
      ∏ i, (|(a i)⁻¹| * ∫ t, (f t)^4 ∂volume) := by
  simp_rw [trial, ← Finset.prod_pow]
  exact tensor_integral a (fun _ t => f t ^ 4)

theorem partial_mass (a : Fin n → ℝ) (f : ℝ → ℝ) (i : Fin n)
    (h : 0 < ∫ t, (f t)^4 ∂volume) :
    (∫ x, (partialTrial a f i x)^4 ∂volume) =
      ((∫ t, (deriv f t)^4 ∂volume) / (∫ t, (f t)^4 ∂volume)) *
        ∫ x, (trial a f x)^4 ∂volume := by
  let F (j : Fin n) (t : ℝ) := if j = i then (deriv f t)^4 else (f t)^4
  have he (x : Space n) : (partialTrial a f i x)^4 = ∏ j, F j (a j * x j) := by
    rw [← mul_prod_erase _ (fun j => F j (a j * x j)) (mem_univ i)]
    unfold partialTrial
    rw [mul_pow, ← Finset.prod_pow]
    congr 1
    · simp [F]
    · exact prod_congr rfl (by intro j hj; simp [F,(mem_erase.mp hj).1])
  simp_rw [he]
  rw [tensor_integral, trial_mass,
    ← mul_prod_erase _ (fun j => |(a j)⁻¹| * ∫ t, F j t ∂volume) (mem_univ i),
    ← mul_prod_erase _ (fun j => |(a j)⁻¹| * ∫ t, (f t)^4 ∂volume) (mem_univ i), ← mul_assoc]
  congr 1
  · simp only [F, ↓reduceIte]
    field_simp
  · exact prod_congr rfl (by intro j hj; simp [F,(mem_erase.mp hj).1])

theorem grad_bound (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space n) :
    ‖fderiv ℝ (trial a f) x‖ ≤ ∑ i, a i * |partialTrial a f i x| := by
  let P : Fin n → Space n →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hP (i : Fin n) : ‖P i‖ ≤ 1 :=
    (P i).opNorm_le_bound zero_le_one (fun v => by simpa [P] using PiLp.norm_apply_le v i)
  let F (i : Fin n) (y : Space n) := f (a i * y i)
  let D (i : Fin n) := deriv f (a i * x i) • (a i • P i)
  have hd (i : Fin n) : HasFDerivAt (F i) (D i) x := by
    have hf' := ((hf.differentiable (by simp)) (a i * x i)).hasDerivAt
    exact hf'.comp_hasFDerivAt x ((P i).hasFDerivAt.const_smul (a i))
  have he := (HasFDerivAt.finsetProd (u := univ) (fun i _ => hd i)).fderiv
  change ‖fderiv ℝ (fun y => ∏ i, F i y) x‖ ≤ _
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  dsimp [D]
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs (a i), abs_of_pos (ha i)]
  calc
    _ ≤ ‖∏ j ∈ univ.erase i, F j x‖ * (‖deriv f (a i * x i)‖ * (a i * 1)) := by
      gcongr
      · exact (ha i).le
      · exact hP i
    _ = _ := by
      simp only [partialTrial, abs_mul, Real.norm_eq_abs, F]
      ring

theorem weighted_sq {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∑ i, a i ≤ 2) (b : Fin n → ℝ) :
    (∑ i, a i * b i)^2 ≤ 2 * ∑ i, a i * (b i)^2 := by
  let s := ∑ i, a i * b i
  have h : 0 ≤ ∑ i, a i * (s - 2 * b i)^2 :=
    sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _)
  have he (i : Fin n) : a i * (s - 2 * b i)^2 =
      a i * s^2 - 4 * s * (a i * b i) + 4 * (a i * b i^2) := by ring
  simp_rw [he] at h
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← mul_sum] at h
  have ht := mul_le_mul_of_nonneg_right hb (sq_nonneg s)
  change s^2 ≤ _
  change 0 ≤ _ - 4 * s * s + _ at h
  linarith only [h, ht]

theorem grad_four {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∑ i, a i ≤ 2) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space n) :
    ‖fderiv ℝ (trial a f) x‖ ^ 4 ≤ 8 * ∑ i, a i * (partialTrial a f i x)^4 := by
  have h := weighted_sq ha hb (fun i => |partialTrial a f i x|)
  simp only [sq_abs] at h
  have h' := weighted_sq ha hb (fun i => partialTrial a f i x ^ 2)
  simp only [← pow_mul] at h'
  have hl := (pow_le_pow_left₀ (norm_nonneg _) (grad_bound a ha hf x) 2).trans h
  have hh := pow_le_pow_left₀ (sq_nonneg _) hl 2
  rw [mul_pow, ← pow_mul] at hh
  norm_num at hh h'
  linarith only [hh,h']

theorem trial_support (a : Fin n → ℝ) {f : ℝ → ℝ}
    (hf : ∀ t ∈ tsupport f, |t| < 1) :
    tsupport (trial a f) ⊆ interior (rect a) := by
  intro x hx
  apply rect_interior
  intro i
  apply hf
  have hpre : support (trial a f) ⊆ (fun y : Space n => a i * y i) ⁻¹' tsupport f := by
    intro y hy
    apply subset_tsupport
    intro hz
    exact hy (Finset.prod_eq_zero (mem_univ i) hz)
  exact closure_minimal hpre (isClosed_closure.preimage
    (continuous_const.mul (EuclideanSpace.proj i).continuous)) hx

theorem partial_support (a : Fin n → ℝ) {f : ℝ → ℝ}
    (hf : ∀ t ∈ tsupport f, |t| < 1) (i : Fin n) :
    support (partialTrial a f i) ⊆ rect a := by
  intro x hx j
  have hc := mul_ne_zero_iff.mp (show deriv f (a i * x i) *
    ∏ k ∈ univ.erase i, f (a k * x k) ≠ 0 from hx)
  apply (hf _ ?_).le
  by_cases he : j = i
  · subst j
    exact support_deriv_subset hc.1
  · apply subset_tsupport
    intro hz
    exact hc.2 (Finset.prod_eq_zero (mem_erase.mpr ⟨he,mem_univ _⟩) hz)

theorem trial_smooth (a : Fin n → ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (trial a f) := by
  unfold trial
  apply contDiff_prod
  intro i _
  have hp : ContDiff ℝ ∞ (fun y : Space n => y i) :=
    (EuclideanSpace.proj i : Space n →L[ℝ] ℝ).contDiff
  exact hf.comp (contDiff_const.mul hp)

theorem partial_cont (a : Fin n → ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin n) : Continuous (partialTrial a f i) := by
  have hcont (j : Fin n) : Continuous (fun x : Space n => a j * x j) :=
    continuous_const.mul (EuclideanSpace.proj j).continuous
  unfold partialTrial
  apply Continuous.mul
  · exact (hf.continuous_deriv (by simp)).comp (hcont i)
  · apply continuous_finsetProd
    intro j _
    exact hf.continuous.comp (hcont j)

theorem partial_integrable {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : ∀ t ∈ tsupport f, |t| < 1) (i : Fin n) :
    Integrable (fun x => (partialTrial a f i x)^4) volume := by
  have hp : HasCompactSupport (partialTrial a f i) :=
    (rect_compact ha).of_isClosed_subset isClosed_closure
      (closure_minimal (partial_support a hs i) (rect_compact ha).isClosed)
  have hc : Continuous (fun x => (partialTrial a f i x)^4) := (partial_cont a hf i).pow 4
  exact hc.integrable_of_hasCompactSupport
    (hp.comp_left (g := fun t : ℝ => t ^ 4) (by simp))

noncomputable def rate (f : ℝ → ℝ) : ℝ :=
  (∫ t, (deriv f t)^4 ∂volume) / (∫ t, (f t)^4 ∂volume)

theorem trial_upper {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∑ i, a i ≤ 2)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : ∀ t ∈ tsupport f, |t| < 1)
    (hm : 0 < ∫ t, (f t)^4 ∂volume) :
    (∫ x, ‖fderiv ℝ (trial a f) x‖ ^ 4 ∂volume) ≤
      16 * rate f * ∫ x, (trial a f x)^4 ∂volume := by
  have hc : HasCompactSupport (trial a f) :=
    (rect_compact ha).of_isClosed_subset isClosed_closure
      ((trial_support a hs).trans interior_subset)
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := (partial_integrable ha hf hs i).const_mul (a i)
  have ht := integral_mono (grad_integrable (trial_smooth a hf) hc)
    ((integrable_finsetSum _ hi).const_mul 8) (grad_four ha hb hf)
  rw [integral_const_mul, integral_finsetSum _ hi] at ht
  simp_rw [integral_const_mul, partial_mass a f _ hm] at ht
  rw [← Finset.sum_mul] at ht
  apply ht.trans
  have hr : 0 ≤ rate f :=
    div_nonneg (integral_nonneg (fun _ => by positivity)) hm.le
  have ht' : 0 ≤ ∫ x, (trial a f x)^4 ∂volume := integral_nonneg (fun _ => by positivity)
  unfold rate at *
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hr ht')]

def values (K : Set (Space n)) : Set ℝ :=
  {q : ℝ | ∃ v : Space n → ℝ,
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ interior K ∧
      0 < mass 4 K v ∧ q = energy 4 K v / mass 4 K v}

theorem values_nonnegative {K : Set (Space n)} {q : ℝ} (hq : q ∈ values K) : 0 ≤ q := by
  obtain ⟨v, _, _, hs, hm, rfl⟩ := hq
  rw [energy_four hs]
  exact div_nonneg (integral_nonneg (fun _ => by positivity)) hm.le

theorem trial_value {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : ∀ t ∈ tsupport f, |t| < 1)
    (hm : 0 < ∫ t, (f t)^4 ∂volume) :
    (∫ x, ‖fderiv ℝ (trial a f) x‖ ^ 4 ∂volume) / (∫ x, (trial a f x)^4 ∂volume) ∈
      values (rect a) := by
  have hc : HasCompactSupport (trial a f) :=
    (rect_compact ha).of_isClosed_subset isClosed_closure
      ((trial_support a hs).trans interior_subset)
  refine ⟨trial a f,trial_smooth a hf,hc,trial_support a hs,?_,?_⟩
  · rw [mass_four (trial_support a hs),trial_mass]
    exact Finset.prod_pos fun i _ => mul_pos (abs_pos.mpr (inv_ne_zero (ha i).ne')) hm
  · rw [mass_four (trial_support a hs),energy_four (trial_support a hs)]

theorem upper {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∑ i, a i ≤ 2)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : ∀ t ∈ tsupport f, |t| < 1)
    (hm : 0 < ∫ t, (f t)^4 ∂volume) :
    firstDirichletPLaplacian 4 (rect a) ≤ 16 * rate f := by
  have hd : 0 < ∫ x, (trial a f x)^4 ∂volume := by
    rw [trial_mass]
    exact Finset.prod_pos fun i _ => mul_pos (abs_pos.mpr (inv_ne_zero (ha i).ne')) hm
  have hl : BddBelow (values (rect a)) := ⟨0,fun _ h => values_nonnegative h⟩
  exact (csInf_le hl (trial_value ha hf hs hm)).trans
    ((div_le_iff₀ hd).mpr (trial_upper ha hb hf hs hm))

theorem lower {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : ∀ t ∈ tsupport f, |t| < 1)
    (hm : 0 < ∫ t, (f t)^4 ∂volume) :
    (n : ℝ)^2 / 256 ≤ firstDirichletPLaplacian 4 (rect (fun _ : Fin n => 1)) := by
  let a : Fin n → ℝ := fun _ => 1
  have hne : (values (rect a)).Nonempty := ⟨_, trial_value (a := a) (fun _ => one_pos) hf hs hm⟩
  apply le_csInf hne
  rintro q ⟨v,hv,hc,ht,hp,rfl⟩
  rw [mass_four ht] at hp
  rw [mass_four ht, energy_four ht, le_div_iff₀ hp]
  have h := lower_integral hv hc (by
    intro x hx
    have hx' := interior_subset (ht (subset_tsupport _ hx))
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa [a, Real.norm_eq_abs] using hx' i
      _ = _ := by simp)
  linarith only [h]

-- Constrain coordinates in s to unit half-width and give the others half-width n.
noncomputable def side (s : Finset (Fin n)) (j : Fin n) : ℝ :=
  if j ∈ s then 1 else (n : ℝ)⁻¹

theorem side_pos (hn : 0 < n) (s : Finset (Fin n)) : ∀ j, 0 < side s j := by
  intro j
  unfold side
  split <;> positivity

theorem side_small (hn : 0 < n) {s : Finset (Fin n)} (hs : s.card ≤ 1) :
    ∑ j, side s j ≤ 2 := by
  calc
    _ ≤ ∑ j : Fin n, ((if j ∈ s then (1 : ℝ) else 0) + (n : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j ∈ s <;> simp [side, hj]
    _ = (s.card : ℝ) + 1 := by
      rw [sum_add_distrib]
      have hh : (n : ℝ) ≠ 0 := by positivity
      simp [mul_inv_cancel₀ hh]
    _ ≤ 2 := by exact_mod_cast (show s.card + 1 ≤ 2 by omega)

theorem rect_insert (hn : 0 < n) (s : Finset (Fin n)) (i : Fin n) :
    rect (side (insert i s)) = rect (side {i}) ∩ rect (side s) := by
  ext x
  have hlo : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hw (j : Fin n) (h : |x j| ≤ 1) : |(n : ℝ)⁻¹ * x j| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ)⁻¹)]
    exact (mul_le_mul_of_nonneg_right hlo (abs_nonneg _)).trans (by simpa using h)
  change (∀ j, |side (insert i s) j * x j| ≤ 1) ↔
    (∀ j, |side {i} j * x j| ≤ 1) ∧ (∀ j, |side s j * x j| ≤ 1)
  rw [← forall_and]
  apply forall_congr'
  intro j
  by_cases hj : j = i
  · subst j
    by_cases hk : i ∈ s
    · simp [side, hk]
    · simpa [side, hk] using hw i
  · by_cases hk : j ∈ s
    · simpa [side, hj, hk] using hw j
    · simp [side, hj, hk]

-- Start with the wide box, then intersect with a slab-shaped box for each coordinate.
theorem iterate (H : wishpool_target_prop) (hn : 0 < n)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : ∀ t ∈ tsupport f, |t| < 1)
    (hm : 0 < ∫ t, (f t)^4 ∂volume) (s : Finset (Fin n)) :
    firstDirichletPLaplacian 4 (rect (side s)) ≤ (s.card + 1 : ℝ) * (16 * rate f) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using upper (side_pos hn (∅ : Finset (Fin n))) (side_small hn (by simp)) hf hs hm
  | @insert i s hi ih =>
    rw [rect_insert hn, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have hi' := upper (side_pos hn {i}) (side_small hn (by simp)) hf hs hm
    have h := H n hn 4 (by norm_num) (by norm_num) _ _
      (rect_body (side_pos hn {i})) (rect_body (side_pos hn s))
    exact h.trans ((add_le_add hi' ih).trans_eq (by ring))

-- A single smooth bump fixes the linear growth coefficient in all dimensions.
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro H
  obtain ⟨f,hs,hc,hf,_,h0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
  have hs' (t : ℝ) (ht : t ∈ tsupport f) : |t| < 1 := by
    simpa [Metric.mem_ball,Real.dist_eq] using hs ht
  have hf' : ContDiff ℝ ∞ f := hf
  have hm : 0 < ∫ t, (f t)^4 ∂volume := by
    have hcont : Continuous (fun t => (f t)^4) := hf'.continuous.pow 4
    have hi : Integrable (fun t => (f t)^4) volume := hcont.integrable_of_hasCompactSupport
      (hc.comp_left (g := fun t : ℝ => t^4) (by simp))
    exact integral_pos_of_integrable_nonneg_nonzero (x := 0) hcont hi
      (fun t => by dsimp; positivity) (by simp [h0])
  have hr : 0 ≤ rate f := div_nonneg (integral_nonneg (fun _ => by positivity)) hm.le
  obtain ⟨n,hn⟩ := exists_nat_gt (8192 * rate f)
  have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hn' : 0 < n := by exact_mod_cast hn0
  have h := iterate H hn' hf' hs' hm Finset.univ
  have he : side (Finset.univ : Finset (Fin n)) = fun _ => 1 := by ext; simp [side]
  rw [he, Finset.card_univ, Fintype.card_fin] at h
  have hb := (lower (n := n) hf' hs' hm).trans h
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  linarith only [mul_lt_mul_of_pos_left hn hn0, mul_le_mul_of_nonneg_right h1 hr,hb]

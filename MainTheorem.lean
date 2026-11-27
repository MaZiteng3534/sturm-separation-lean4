import Mathlib

noncomputable section

open Set Real

def wronskian (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t * deriv g t - g t * deriv f t

structure HasConsecutiveZerosAt (f : ℝ → ℝ) (a b : ℝ) : Prop where
  lt : a < b
  zero_left : f a = 0
  zero_right : f b = 0
  no_zeros : ∀ t ∈ Ioo a b, f t ≠ 0

lemma wronskian_at_zero_left {f g : ℝ → ℝ} {t : ℝ} (hf : f t = 0) :
    wronskian f g t = -(g t * deriv f t) := by
  simp [wronskian, hf]

lemma wronskian_antisymm (f g : ℝ → ℝ) (t : ℝ) :
    wronskian g f t = -(wronskian f g t) := by
  unfold wronskian; ring

lemma ne_zero_of_wronskian_ne_zero {f g : ℝ → ℝ} {t : ℝ}
    (hf : f t = 0) (hW : wronskian f g t ≠ 0) : g t ≠ 0 := by
  exact fun hg => hW <| by simpa [ hf, hg, wronskian ] ;

lemma deriv_ne_zero_of_wronskian_ne_zero {f g : ℝ → ℝ} {t : ℝ}
    (hf : f t = 0) (hW : wronskian f g t ≠ 0) : deriv f t ≠ 0 := by
  unfold wronskian at hW; aesop;

lemma pos_or_neg_of_no_zeros {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Ioo a b)) (hne : ∀ t ∈ Ioo a b, f t ≠ 0) :
    (∀ t ∈ Ioo a b, 0 < f t) ∨ (∀ t ∈ Ioo a b, f t < 0) := by
  contrapose! hne;
  have h_ivt : IsConnected (f '' Set.Ioo a b) := by
    exact ⟨ Set.Nonempty.image _ ⟨ _, hne.1.choose_spec.1 ⟩, isPreconnected_Ioo.image _ hf ⟩;
  exact h_ivt.Icc_subset ( Set.mem_image_of_mem f hne.1.choose_spec.1 ) ( Set.mem_image_of_mem f hne.2.choose_spec.1 ) ⟨ hne.1.choose_spec.2, hne.2.choose_spec.2 ⟩

lemma mul_pos_of_no_zeros_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hne : ∀ t ∈ Icc a b, f t ≠ 0) :
    0 < f a * f b := by
  cases lt_or_gt_of_ne ( hne a <| by simp +decide [ hab.le ] ) <;> cases lt_or_gt_of_ne ( hne b <| by simp +decide [ hab.le ] ) <;> simp_all +decide [ mul_pos_iff ];
  · have h_ivt : ∃ c ∈ Set.Ioo a b, f c = 0 := by
      apply_rules [ intermediate_value_Ioo ] ; linarith;
      constructor <;> linarith;
    exact False.elim <| hne _ h_ivt.choose_spec.1.1.le h_ivt.choose_spec.1.2.le h_ivt.choose_spec.2;
  · have h_ivt : ∃ c ∈ Set.Ioo a b, f c = 0 := by
      apply_rules [ intermediate_value_Ioo' ] ; linarith;
      constructor <;> linarith;
    exact False.elim <| hne _ h_ivt.choose_spec.1.1.le h_ivt.choose_spec.1.2.le h_ivt.choose_spec.2

lemma deriv_nonneg_of_pos_right {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfa : f a = 0) (hdf : DifferentiableAt ℝ f a)
    (hpos : ∀ t ∈ Ioo a b, 0 < f t) : 0 ≤ deriv f a := by
  have h_deriv_def : Filter.Tendsto (fun h => (f (a + h) - f a) / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv f a)) := by
    simpa [ div_eq_inv_mul ] using hdf.hasDerivAt.tendsto_slope_zero_right;
  refine' le_of_tendsto_of_tendsto tendsto_const_nhds h_deriv_def _;
  filter_upwards [ Ioo_mem_nhdsGT_of_mem ⟨ le_rfl, sub_pos.mpr hab ⟩ ] with x hx using div_nonneg ( sub_nonneg_of_le <| by linarith [ hpos ( a + x ) ⟨ by linarith [ hx.1 ], by linarith [ hx.2 ] ⟩ ] ) hx.1.le

lemma deriv_nonpos_of_pos_left {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfb : f b = 0) (hdf : DifferentiableAt ℝ f b)
    (hpos : ∀ t ∈ Ioo a b, 0 < f t) : deriv f b ≤ 0 := by
  have h_deriv_b : Filter.Tendsto (fun h => (f (b + h) - f b) / h) (nhdsWithin 0 (Set.Iio 0)) (nhds (deriv f b)) := by
    simpa [ div_eq_inv_mul ] using hdf.hasDerivAt.tendsto_slope_zero_left;
  exact le_of_tendsto h_deriv_b ( Filter.eventually_of_mem ( Ioo_mem_nhdsLT <| show 0 > a - b by linarith ) fun x hx => div_nonpos_of_nonneg_of_nonpos ( by linarith [ hpos ( b + x ) ⟨ by linarith [ hx.1 ], by linarith [ hx.2 ] ⟩ ] ) hx.2.le )

lemma deriv_prod_neg_at_consecutive_zeros {f : ℝ → ℝ} {a b : ℝ}
    (hzeros : HasConsecutiveZerosAt f a b)
    (hf : Differentiable ℝ f)
    (hcont : ContinuousOn f (Ioo a b))
    (ha : deriv f a ≠ 0) (hb : deriv f b ≠ 0) :
    deriv f a * deriv f b < 0 := by
  by_cases h_pos : (∀ t ∈ Set.Ioo a b, 0 < f t) ∨ (∀ t ∈ Set.Ioo a b, f t < 0);
  · cases' h_pos with h_pos_case1 h_pos_case2;
    · have h_deriv_a_nonneg : 0 ≤ deriv f a := by
        apply deriv_nonneg_of_pos_right hzeros.lt hzeros.zero_left hf.differentiableAt h_pos_case1;
      have h_deriv_b_nonpos : deriv f b ≤ 0 := by
        apply deriv_nonpos_of_pos_left hzeros.lt hzeros.zero_right hf.differentiableAt h_pos_case1;
      exact mul_neg_of_pos_of_neg ( lt_of_le_of_ne h_deriv_a_nonneg ha.symm ) ( lt_of_le_of_ne h_deriv_b_nonpos hb );
    · have h_deriv_a_nonpos : deriv f a ≤ 0 := by
        have h_deriv_a_nonpos : Filter.Tendsto (fun h => f (a + h) / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv f a)) := by
          have h_deriv_a_nonpos : HasDerivAt f (deriv f a) a := by
            exact hf.differentiableAt.hasDerivAt;
          rw [ hasDerivAt_iff_tendsto_slope_zero ] at h_deriv_a_nonpos;
          convert h_deriv_a_nonpos.mono_left <| nhdsWithin_mono _ _ using 2 <;> norm_num [ div_eq_inv_mul, hzeros.zero_left ];
        exact le_of_tendsto h_deriv_a_nonpos ( Filter.eventually_of_mem ( Ioo_mem_nhdsGT_of_mem ⟨ le_rfl, sub_pos.mpr hzeros.lt ⟩ ) fun x hx => div_nonpos_of_nonpos_of_nonneg ( le_of_lt ( h_pos_case2 _ ⟨ by linarith [ hx.1 ], by linarith [ hx.2, hzeros.lt ] ⟩ ) ) hx.1.le );
      have h_deriv_b_nonneg : deriv f b ≥ 0 := by
        have h_deriv_b_nonneg : Filter.Tendsto (fun t => (f t - f b) / (t - b)) (nhdsWithin b (Set.Iio b)) (nhds (deriv f b)) := by
          have h_deriv_b_nonneg : HasDerivAt f (deriv f b) b := by
            exact hf.differentiableAt.hasDerivAt;
          rw [ hasDerivAt_iff_tendsto_slope ] at h_deriv_b_nonneg;
          simpa [ div_eq_inv_mul ] using h_deriv_b_nonneg.mono_left ( nhdsWithin_mono _ <| by simp +decide );
        refine' le_of_tendsto_of_tendsto tendsto_const_nhds h_deriv_b_nonneg _;
        filter_upwards [ Ioo_mem_nhdsLT hzeros.lt ] with t ht using div_nonneg_of_nonpos ( by linarith [ h_pos_case2 t ht, hzeros.zero_right ] ) ( by linarith [ ht.1, ht.2 ] );
      exact mul_neg_of_neg_of_pos ( lt_of_le_of_ne h_deriv_a_nonpos ha ) ( lt_of_le_of_ne h_deriv_b_nonneg ( Ne.symm hb ) );
  · apply False.elim;
    apply h_pos;
    apply pos_or_neg_of_no_zeros hzeros.lt hcont;
    exact hzeros.no_zeros

lemma continuous_wronskian {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Continuous (wronskian f g) := by
  exact Continuous.sub ( Continuous.mul ( hf.continuous ) ( hg.continuous_deriv le_rfl ) ) ( Continuous.mul ( hg.continuous ) ( hf.continuous_deriv le_rfl ) )

lemma exists_zero_of_neg_mul {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hsgn : f a * f b < 0) :
    ∃ c ∈ Ioo a b, f c = 0 := by
  rw [ mul_neg_iff ] at hsgn;
  rcases hsgn with h | h <;> [ exact intermediate_value_Ioo' hab.le hf ( by aesop ) ; exact intermediate_value_Ioo hab.le hf ( by aesop ) ]

lemma exists_consecutive_zeros_between {f : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hf : Continuous f) (hlt : c₁ < c₂) (h1 : f c₁ = 0) (h2 : f c₂ = 0)
    (hne : ∃ t ∈ Ioo c₁ c₂, f t ≠ 0) :
    ∃ d₁ d₂, c₁ ≤ d₁ ∧ d₂ ≤ c₂ ∧ HasConsecutiveZerosAt f d₁ d₂ := by
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ ∈ Set.Ioo c₁ c₂, f t₀ ≠ 0 := hne
  have h_nonzero_interval : ∃ d₁ d₂, c₁ ≤ d₁ ∧ d₂ ≤ c₂ ∧ d₁ < t₀ ∧ t₀ < d₂ ∧ ∀ t ∈ Set.Ioo d₁ d₂, f t ≠ 0 ∧ f d₁ = 0 ∧ f d₂ = 0 := by
    obtain ⟨d₁, hd₁⟩ : ∃ d₁ ∈ Set.Icc c₁ t₀, f d₁ = 0 ∧ ∀ d ∈ Set.Icc c₁ t₀, f d = 0 → d ≤ d₁ := by
      have h_nonzero_interval : IsCompact {d ∈ Set.Icc c₁ t₀ | f d = 0} := by
        exact CompactIccSpace.isCompact_Icc.of_isClosed_subset ( isClosed_Icc.inter ( isClosed_eq hf continuous_const ) ) fun x hx => hx.1;
      have := h_nonzero_interval.exists_isGreatest;
      exact Exists.elim ( this ⟨ c₁, ⟨ le_rfl, ht₀.1.1.le ⟩, h1 ⟩ ) fun x hx => ⟨ x, hx.1.1, hx.1.2, fun d hd hd' => hx.2 ⟨ hd, hd' ⟩ ⟩;
    obtain ⟨d₂, hd₂⟩ : ∃ d₂ ∈ Set.Icc t₀ c₂, f d₂ = 0 ∧ ∀ d ∈ Set.Icc t₀ c₂, f d = 0 → d₂ ≤ d := by
      have h_nonzero_interval : ∃ d₂ ∈ Set.Icc t₀ c₂, f d₂ = 0 := by
        exact ⟨ c₂, ⟨ ht₀.1.2.le, le_rfl ⟩, h2 ⟩;
      have h_nonzero_interval : IsCompact {d ∈ Set.Icc t₀ c₂ | f d = 0} := by
        exact CompactIccSpace.isCompact_Icc.of_isClosed_subset ( isClosed_Icc.inter ( isClosed_eq hf continuous_const ) ) fun x hx => hx.1;
      have := h_nonzero_interval.exists_isLeast;
      exact Exists.elim ( this ‹_› ) fun x hx => ⟨ x, hx.1.1, hx.1.2, fun d hd₁ hd₂ => hx.2 ⟨ hd₁, hd₂ ⟩ ⟩;
    grind;
  obtain ⟨ d₁, d₂, h₁, h₂, h₃, h₄, h₅ ⟩ := h_nonzero_interval; exact ⟨ d₁, d₂, h₁, h₂, ⟨ by linarith, h₅ t₀ ⟨ by linarith, by linarith ⟩ |>.2.1, h₅ t₀ ⟨ by linarith, by linarith ⟩ |>.2.2, fun t ht => h₅ t ht |>.1 ⟩ ⟩ ;

theorem thm_expelling (y₁ y₂ : ℝ → ℝ) (a b : ℝ)
    (hy₁ : ContDiff ℝ 1 y₁) (hy₂ : ContDiff ℝ 1 y₂)
    (hW : ∀ t ∈ Icc a b, wronskian y₁ y₂ t ≠ 0)
    (hzeros : HasConsecutiveZerosAt y₁ a b) :
    ∃ c ∈ Ioo a b, y₂ c = 0 := by
  by_contra h_contra
  have h1 : y₂ a ≠ 0 ∧ y₂ b ≠ 0 := by
    exact ⟨ fun h => hW a ⟨ le_rfl, hzeros.lt.le ⟩ <| by unfold wronskian; simp +decide [ h, hzeros.zero_left ], fun h => hW b ⟨ hzeros.lt.le, le_rfl ⟩ <| by unfold wronskian; simp +decide [ h, hzeros.zero_right ] ⟩ ;
  have h2 : deriv y₁ a ≠ 0 ∧ deriv y₁ b ≠ 0 := by
    exact ⟨ fun h => hW a ⟨ le_rfl, hzeros.lt.le ⟩ <| by unfold wronskian; simp +decide [ h, hzeros.zero_left ], fun h => hW b ⟨ hzeros.lt.le, le_rfl ⟩ <| by unfold wronskian; simp +decide [ h, hzeros.zero_right ] ⟩
  have h3 : y₂ a * y₂ b > 0 := by
    apply mul_pos_of_no_zeros_Icc hzeros.lt hy₂.continuous.continuousOn;
    intro t ht; cases eq_or_lt_of_le ht.1 <;> cases eq_or_lt_of_le ht.2 <;> aesop;
  have h4 : deriv y₁ a * deriv y₁ b < 0 := by
    apply_rules [ deriv_prod_neg_at_consecutive_zeros ];
    · fun_prop;
    · exact hy₁.continuous.continuousOn;
    · tauto;
    · tauto
  have h5 : wronskian y₁ y₂ a * wronskian y₁ y₂ b < 0 := by
    simp_all +decide [ wronskian ];
    rw [ hzeros.zero_left, hzeros.zero_right ] ; nlinarith;
  have h6 : ∃ γ ∈ Set.Ioo a b, wronskian y₁ y₂ γ = 0 := by
    apply exists_zero_of_neg_mul; exact hzeros.lt; exact ( continuous_wronskian hy₁ hy₂ |> Continuous.continuousOn ) ; exact h5;
  have h7 : False := by
    exact hW _ ⟨ h6.choose_spec.1.1.le, h6.choose_spec.1.2.le ⟩ h6.choose_spec.2
  exact h7

theorem conj_complete (y₁ y₂ : ℝ → ℝ) (a b : ℝ)
    (hy₁ : ContDiff ℝ 1 y₁) (hy₂ : ContDiff ℝ 1 y₂)
    (hW : ∀ t ∈ Icc a b, wronskian y₁ y₂ t ≠ 0)
    (hzeros : HasConsecutiveZerosAt y₁ a b) :
    ∃ c ∈ Ioo a b, y₂ c = 0 ∧
      ∀ c' ∈ Ioo a b, y₂ c' = 0 → c' = c := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ ∈ Set.Ioo a b, y₂ c₁ = 0 := by
    apply_rules [ thm_expelling ];
  refine' ⟨ c₁, hc₁.1, hc₁.2, _ ⟩;
  intro c' hc' hc'_zero
  by_contra h_neq;
  wlog h_lt : c₁ < c' generalizing c₁ c';
  · grind;
  · obtain ⟨d₁, d₂, hd₁d₂⟩ : ∃ d₁ d₂, c₁ ≤ d₁ ∧ d₂ ≤ c' ∧ HasConsecutiveZerosAt y₂ d₁ d₂ := by
      apply exists_consecutive_zeros_between (hy₂.continuous) h_lt hc₁.right hc'_zero;
      by_cases h_zero : ∀ t ∈ Set.Ioo c₁ c', y₂ t = 0;
      · have h_wronskian_zero : ∀ t ∈ Set.Ioo c₁ c', wronskian y₁ y₂ t = 0 := by
          intros t ht
          have h_deriv_zero : deriv y₂ t = 0 := by
            exact HasDerivAt.deriv ( HasDerivAt.congr_of_eventuallyEq ( hasDerivAt_const _ _ ) ( Filter.eventuallyEq_of_mem ( Ioo_mem_nhds ht.1 ht.2 ) fun x hx => h_zero x hx ) );
          unfold wronskian; aesop;
        exact absurd ( h_wronskian_zero ( ( c₁ + c' ) / 2 ) ⟨ by linarith, by linarith ⟩ ) ( hW _ ⟨ by linarith [ hc₁.1.1, hc₁.1.2, hc'.1, hc'.2 ], by linarith [ hc₁.1.1, hc₁.1.2, hc'.1, hc'.2 ] ⟩ );
      · exact by push_neg at h_zero; exact h_zero;
    obtain ⟨e, he⟩ : ∃ e ∈ Set.Ioo d₁ d₂, y₁ e = 0 := by
      apply thm_expelling y₂ y₁ d₁ d₂ hy₂ hy₁;
      · intros t ht; exact (by
        exact fun h => hW t ⟨ by linarith [ ht.1, hc₁.1.1 ], by linarith [ ht.2, hc'.2 ] ⟩ ( by unfold wronskian at *; linarith ));
      · exact hd₁d₂.2.2;
    exact hzeros.no_zeros e ⟨ by linarith [ he.1.1, hc₁.1.1 ], by linarith [ he.1.2, hc'.2 ] ⟩ he.2

end

import Target

lemma kl_m_pos (n : ℕ) : 0 < klM n := Nat.factorial_pos _

lemma kl_u_step (n : ℕ) :
    klU (n + 1) = (List.replicate (2 * klM n) (klU n)).flatten ++
      (List.replicate (klM n) (klV n)).flatten := by
  simp only [klU, klV, klWords]

lemma kl_v_step (n : ℕ) :
    klV (n + 1) = (List.replicate (klM n) (klU n)).flatten ++
      (List.replicate (2 * klM n) (klV n)).flatten := by
  simp only [klU, klV, klWords]

lemma kl_repeat_length (w : List (Fin 2)) (a : ℕ) :
    (List.replicate a w).flatten.length = a * w.length := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul,
      Nat.add_comm]

lemma kl_v_length (n : ℕ) : (klV n).length = klH n := by
  unfold klH
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kl_v_step, kl_u_step, List.length_append, List.length_append,
      kl_repeat_length, kl_repeat_length, kl_repeat_length, kl_repeat_length, ih]
    exact Nat.add_comm _ _

lemma kl_h_step (n : ℕ) : klH (n + 1) = 3 * klM n * klH n := by
  change (klU (n + 1)).length = _
  rw [kl_u_step, List.length_append, kl_repeat_length, kl_repeat_length, kl_v_length]
  change 2 * klM n * klH n + klM n * klH n = _
  ring

lemma kl_h_pos (n : ℕ) : 0 < klH n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [kl_h_step]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (kl_m_pos n)) ih

lemma kl_repeat_get (w : List (Fin 2)) {a r j : ℕ} (hr : r < a) (hj : j < w.length) :
    (List.replicate a w).flatten[r * w.length + j]? = w[j]? := by
  induction r generalizing a with
  | zero =>
    cases a with
    | zero => omega
    | succ a =>
      rw [List.replicate_succ, List.flatten_cons, Nat.zero_mul, Nat.zero_add,
        List.getElem?_append_left hj]
  | succ r ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [List.replicate_succ, List.flatten_cons, Nat.succ_mul,
        List.getElem?_append_right (by omega),
        show r * w.length + w.length + j - w.length = r * w.length + j by omega]
      exact ih (by omega)

lemma kl_inside {r a j h : ℕ} (hr : r < a) (hj : j < h) : r * h + j < a * h := by
  have hh := Nat.mul_le_mul_right h (show r + 1 ≤ a from hr)
  rw [Nat.succ_mul] at hh
  omega

lemma kl_two_runs (u v : List (Fin 2)) {a b r j h : ℕ}
    (hu : u.length = h) (hv : v.length = h) (hr : r < a + b) (hj : j < h) :
    ((List.replicate a u).flatten ++ (List.replicate b v).flatten).getD (r * h + j) 0 =
      (if a ≤ r then v else u).getD j 0 := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases ha : a ≤ r
  · have hle : (List.replicate a u).flatten.length ≤ r * h + j := by
      rw [kl_repeat_length, hu]
      exact le_trans (Nat.mul_le_mul_right h ha) (Nat.le_add_right _ _)
    rw [ite_eq_left ha, List.getElem?_append_right hle, kl_repeat_length, hu]
    have hi : r * h + j - a * h = (r - a) * v.length + j := by
      rw [hv, Nat.sub_mul]
      have := Nat.mul_le_mul_right h ha
      omega
    rw [hi, kl_repeat_get v (by omega) (by omega)]
  · have hlt : r * h + j < (List.replicate a u).flatten.length := by
      rw [kl_repeat_length, hu]
      exact kl_inside (by omega) hj
    rw [ite_eq_right ha, List.getElem?_append_left hlt, ← hu, kl_repeat_get u (by omega) (by omega)]

def klChild (m : ℕ) (b : Bool) (r : ℕ) : Bool :=
  if b then decide (m ≤ r) else decide (2 * m ≤ r)

lemma kl_split_letter (n : ℕ) (b : Bool) {r j : ℕ}
    (hr : r < 3 * klM n) (hj : j < klH n) :
    klTileLetter (n + 1) b (r * klH n + j) = klTileLetter n (klChild (klM n) b r) j := by
  cases b
  · simp only [klTileLetter, klChild, Bool.false_eq_true, ite_false, decide_eq_true_eq, kl_u_step]
    exact kl_two_runs _ _ rfl (kl_v_length n) (by omega) hj
  · simp only [klTileLetter, klChild, ite_true, decide_eq_true_eq, kl_v_step]
    exact kl_two_runs _ _ rfl (kl_v_length n) (by omega) hj

lemma kl_coordinates (x : ℤ) {h : ℕ} (hh : 0 < h) :
    ∃ k : ℤ, ∃ r : ℕ, r < h ∧ (r : ℤ) + h * k = x := by
  have hp : (0 : ℤ) < h := by omega
  have hlo := Int.emod_nonneg x hp.ne'
  have hhi := Int.emod_lt_of_pos x hp
  exact ⟨x / h, (x % h).toNat, by omega, by rw [Int.toNat_of_nonneg hlo, Int.emod_add_mul_ediv]⟩

lemma kl_read_coords {x k : ℤ} {h r : ℕ} (hr : r < h) (he : (r : ℤ) + h * k = x) :
    x / (h : ℤ) = k ∧ (x % (h : ℤ)).toNat = r := by
  have hd := (Int.ediv_emod_unique (a := x) (b := (h : ℤ)) (r := (r : ℤ)) (q := k) (by omega)).mpr
    ⟨he, by omega, by omega⟩
  exact ⟨hd.1, by rw [hd.2, Int.toNat_natCast]⟩

lemma kl_concat_at (n θ : ℕ) (t : ℤ → Bool) {i k : ℤ} {j : ℕ}
    (hj : j < klH n) (he : (j : ℤ) + klH n * k = i + θ) :
    klConcat n θ t i = klTileLetter n (t k) j := by
  obtain ⟨hq, hr⟩ := kl_read_coords hj he
  unfold klConcat
  rw [hq, hr]

def klExpand (m q : ℕ) (t : ℤ → Bool) (i : ℤ) : Bool :=
  klChild m (t ((i + q) / ((3 * m : ℕ) : ℤ))) (((i + q) % ((3 * m : ℕ) : ℤ)).toNat)

lemma kl_expand_at (m q : ℕ) (t : ℤ → Bool) {i k : ℤ} {r : ℕ}
    (hr : r < 3 * m) (he : (r : ℤ) + ((3 * m : ℕ) : ℤ) * k = i + q) :
    klExpand m q t i = klChild m (t k) r := by
  obtain ⟨hq, hs⟩ := kl_read_coords hr he
  unfold klExpand
  rw [hq, hs]

-- Combine a coordinate within a child and the child's coordinate within its parent.
lemma kl_combine_coords {θ h d r j : ℕ} {i a k : ℤ}
    (hj : (j : ℤ) + h * a = i + ((θ % h : ℕ) : ℤ))
    (hr : (r : ℤ) + d * k = a + ((θ / h : ℕ) : ℤ)) :
    ((r * h + j : ℕ) : ℤ) + ((d * h : ℕ) : ℤ) * k = i + θ := by
  have he : ((θ % h : ℕ) : ℤ) + h * ((θ / h : ℕ) : ℤ) = θ := by
    exact_mod_cast Nat.mod_add_div θ h
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  linear_combination hj + (h : ℤ) * hr + he

lemma kl_refine (n θ : ℕ) (t : ℤ → Bool) :
    klConcat (n + 1) θ t =
      klConcat n (θ % klH n) (klExpand (klM n) (θ / klH n) t) := by
  funext i
  obtain ⟨a, j, hj, ej⟩ := kl_coordinates (i + ((θ % klH n : ℕ) : ℤ)) (kl_h_pos n)
  obtain ⟨k, r, hr, er⟩ := kl_coordinates (a + ((θ / klH n : ℕ) : ℤ))
    (Nat.mul_pos (show 0 < 3 by decide) (kl_m_pos n))
  have hp := kl_inside hr hj
  have ep := kl_combine_coords ej er
  rw [← kl_h_step] at hp ep
  rw [kl_concat_at _ _ _ hp ep, kl_split_letter n _ hr hj,
    kl_concat_at _ _ _ hj ej, kl_expand_at _ _ _ hr er]

-- The transition across the start of parent zero is always true, false.
lemma kl_marker {m : ℕ} (hm : 0 < m) (q : ℕ) (t : ℤ → Bool) :
    klExpand m q t (-(q : ℤ) - 1) = true ∧ klExpand m q t (-(q : ℤ)) = false := by
  constructor
  · rw [kl_expand_at m q t (k := -1) (r := 3 * m - 1) (by omega) (by
      rw [mul_neg_one]
      omega)]
    cases t (-1) <;> simp [klChild] <;> omega
  · rw [kl_expand_at m q t (k := 0) (r := 0) (by omega) (by rw [mul_zero]; omega)]
    cases t 0 <;> simp [klChild] <;> omega

lemma kl_phase_le {m q p : ℕ} {t s : ℤ → Bool} (hm : 0 < m) (hp : p < 3 * m)
    (he : klExpand m q t = klExpand m p s) : p ≤ q := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ := kl_marker hm q t
  rw [he, kl_expand_at m p s (k := 0) (r := p - q - 1) (by omega)
    (by rw [mul_zero]; omega)] at h₁
  rw [he, kl_expand_at m p s (k := 0) (r := p - q) (by omega)
    (by rw [mul_zero]; omega)] at h₂
  cases hb : s 0 <;> simp [klChild, hb] at h₁ h₂ <;> omega

-- At offset m, the short initial run has finished and the long one has not.
lemma kl_parent_type {m : ℕ} (hm : 0 < m) (q : ℕ) (t : ℤ → Bool) (k : ℤ) :
    klExpand m q t (3 * (m : ℤ) * k - q + m) = t k := by
  rw [kl_expand_at m q t (k := k) (r := m) (by omega) (by push_cast; ring)]
  cases t k <;> simp [klChild]
  omega

lemma kl_expand_inj {m q p : ℕ} {t s : ℤ → Bool}
    (hm : 0 < m) (hq : q < 3 * m) (hp : p < 3 * m)
    (he : klExpand m q t = klExpand m p s) : q = p ∧ t = s := by
  have h := Nat.le_antisymm (kl_phase_le hm hq he.symm) (kl_phase_le hm hp he)
  subst p
  refine ⟨rfl, ?_⟩
  funext k
  exact (kl_parent_type hm q t k).symm.trans
    ((congrFun he _).trans (kl_parent_type hm q s k))

lemma kl_zero_inj (b c : Bool) : klTileLetter 0 b 0 = klTileLetter 0 c 0 → b = c := by
  cases b <;> cases c <;> decide

lemma kl_concat_inj (n : ℕ) {θ φ : ℕ} {t s : ℤ → Bool}
    (hθ : θ < klH n) (hφ : φ < klH n) (he : klConcat n θ t = klConcat n φ s) :
    θ = φ ∧ t = s := by
  induction n generalizing θ φ t s with
  | zero =>
    change θ < 1 at hθ
    change φ < 1 at hφ
    obtain rfl : θ = 0 := by omega
    obtain rfl : φ = 0 := by omega
    refine ⟨rfl, ?_⟩
    funext k
    have hk : (0 : ℤ) + klH 0 * k = k + ((0 : ℕ) : ℤ) := by
      simp [show klH 0 = 1 from rfl]
    apply kl_zero_inj
    rw [← kl_concat_at 0 0 t (kl_h_pos 0) hk, ← kl_concat_at 0 0 s (kl_h_pos 0) hk, he]
  | succ n ih =>
    rw [kl_refine, kl_refine n φ] at he
    have hp := kl_h_pos n
    obtain ⟨hr, hs⟩ := ih (Nat.mod_lt θ hp) (Nat.mod_lt φ hp) he
    rw [kl_h_step] at hθ hφ
    obtain ⟨hq, ht⟩ := kl_expand_inj (kl_m_pos n) ((Nat.div_lt_iff_lt_mul hp).mpr hθ)
      ((Nat.div_lt_iff_lt_mul hp).mpr hφ) hs
    refine ⟨?_, ht⟩
    calc
      θ = θ % klH n + klH n * (θ / klH n) := (Nat.mod_add_div _ _).symm
      _ = φ % klH n + klH n * (φ / klH n) := by rw [hr, hq]
      _ = φ := Nat.mod_add_div _ _

def klReading (n : ℕ) (p : Fin (klH n) × (ℤ → Bool)) : klYn n :=
  ⟨klConcat n p.1.val p.2, p.1.val, p.1.isLt, p.2, rfl⟩

lemma kl_reading_bijective (n : ℕ) : Function.Bijective (klReading n) := by
  constructor
  · intro p q he
    obtain ⟨hθ, ht⟩ := kl_concat_inj n (t := p.2) (s := q.2) p.1.isLt q.1.isLt
      (congrArg Subtype.val he)
    exact Prod.ext (Fin.ext hθ) ht
  · rintro ⟨y, θ, hθ, t, rfl⟩
    exact ⟨(⟨θ, hθ⟩, t), rfl⟩

lemma kl_reading_continuous (n : ℕ) : Continuous (klReading n) := by
  apply continuous_prod_of_discrete_left.mpr
  intro θ
  have h : Continuous (klConcat n θ.val) := by
    apply continuous_pi
    intro i
    let k := (i + θ.val) / (klH n : ℤ)
    let j := ((i + θ.val) % (klH n : ℤ)).toNat
    have hc : Continuous (fun b => klTileLetter n b j) := continuous_of_discreteTopology
    exact hc.comp (continuous_apply k)
  exact h.subtype_mk (p := fun y => y ∈ klYn n) (fun t => ⟨θ.val, θ.isLt, t, rfl⟩)

lemma kl_decoder (n : ℕ) :
    ∃ f : klYn n → ℕ × (ℤ → Bool), Continuous f ∧
      ∀ y : klYn n, (f y).1 < klH n ∧ (y : ℤ → Fin 2) = klConcat n (f y).1 (f y).2 := by
  let e := Equiv.ofBijective (klReading n) (kl_reading_bijective n)
  have he : Continuous e := kl_reading_continuous n
  let g := he.homeoOfEquivCompactToT2
  refine ⟨fun y => ((g.symm y).1.val, (g.symm y).2), ?_, ?_⟩
  · have hv : Continuous (Fin.val : Fin (klH n) → ℕ) := continuous_of_discreteTopology
    exact (hv.comp g.symm.continuous.fst).prodMk g.symm.continuous.snd
  · intro y
    exact ⟨(g.symm y).1.isLt, congrArg Subtype.val (g.apply_symm_apply y).symm⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  refine ⟨?_, kl_decoder n, ?_⟩
  · rintro y ⟨θ, hθ, t, hy⟩
    refine ⟨(θ, t), ⟨hθ, hy⟩, ?_⟩
    rintro ⟨φ, s⟩ ⟨hφ, hs⟩
    obtain ⟨hp, ht⟩ := kl_concat_inj n hφ hθ (hs.symm.trans hy)
    exact Prod.ext hp ht
  · intro y _ θ' t' θ t _ hy' hθ hy
    have he := hy.symm.trans (hy'.trans (kl_refine n θ' t'))
    obtain ⟨hp, ht⟩ := kl_concat_inj n hθ (Nat.mod_lt θ' (kl_h_pos n)) he
    refine ⟨hp, ?_⟩
    intro k r hr
    rw [ht]
    exact kl_expand_at _ _ _ (k := k) hr (by push_cast; ring)

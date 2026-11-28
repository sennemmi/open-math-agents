import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1

-- Credit: @sennemmi
-- The span certificate is adapted from @justusklocke-cloud's accepted reduction
-- in PR #19448. The span values and the descending enumeration originate in
-- Borwein–Mossinghoff, Math. Comp. 72 (2003), Algorithms 2 and 4.

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1

open Finset

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The finite span certificates use a bitmask search after translation
to minimum 1. A common shift encodes the cardinality of each subset in its
sum. The kernel computes only the searches for these short intervals. -/
private theorem span_certificate (k B : ℕ)
    (hkB : (k = 4 ∧ B = 3) ∨ (k = 5 ∧ B = 6) ∨ (k = 6 ∧ B = 12) ∨
      (k = 7 ∧ B = 21))
    (A : Finset ℕ) (lo : ℕ) (hlo : lo ∈ A) (hA : A ⊆ Icc lo (lo + B))
    (hc : A.card = k) :
    ¬ (∀ S ⊆ A, ∀ T ⊆ A, S.card = T.card → S.sum id = T.sum id → S = T) := by
  let mask (l : List ℕ) : ℕ := l.foldr (fun a bits => bits ||| (bits <<< a)) 1
  let hasSubsetSum (A : Finset ℕ) (n : ℕ) : Prop := ∃ S ⊆ A, S.sum id = n
  let distinctSums (A : Finset ℕ) : Prop :=
    ∀ S ⊆ A, ∀ T ⊆ A, S.sum id = T.sum id → S = T
  let pseudoDistinct (A : Finset ℕ) : Prop :=
    ∀ S ⊆ A, ∀ T ⊆ A, S.card = T.card → S.sum id = T.sum id → S = T
  let addWeight (offset : ℕ) : ℕ ↪ ℕ :=
    ⟨fun x => x + offset, fun _ _ h => Nat.add_right_cancel h⟩

  -- Branch on choosing the largest remaining index. An overlapping shifted
  -- mask discards the branch that chooses it.
  let search (weight : ℕ → ℕ) (k b bits : ℕ) : Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
      (fun k _ => k == 0)
      (fun b recur k bits =>
        match k with
        | 0 => true
        | k + 1 =>
          let shifted := bits <<< weight (b + 1)
          ((bits &&& shifted == 0) && recur k (bits ||| shifted)) || recur (k + 1) bits)
      b k bits
  have mask_nil : mask [] = 1 := rfl
  have mask_cons (a : ℕ) (l : List ℕ) :
      mask (a :: l) = mask l ||| (mask l <<< a) := rfl
  have search_zero_k (weight : ℕ → ℕ) (b bits : ℕ) :
      search weight 0 b bits = true := by cases b <;> rfl
  have search_succ (weight : ℕ → ℕ) (k b bits : ℕ) :
      search weight (k + 1) (b + 1) bits =
        let shifted := bits <<< weight (b + 1)
        ((bits &&& shifted == 0) && search weight k b (bits ||| shifted)) ||
          search weight (k + 1) b bits := rfl

  have distinct_mono {A B : Finset ℕ} (hAB : A ⊆ B) (hB : distinctSums B) :
      distinctSums A := by
    intro S hS T hT h
    exact hB S (hS.trans hAB) T (hT.trans hAB) h

  have has_subset_sum_insert {a n : ℕ} {A : Finset ℕ} (ha : a ∉ A) :
      hasSubsetSum (insert a A) n ↔ hasSubsetSum A n ∨
        a ≤ n ∧ hasSubsetSum A (n - a) := by
    constructor
    · rintro ⟨S, hS, hsum⟩
      by_cases hm : a ∈ S
      · right
        have Tsub : S.erase a ⊆ A := by
          intro b hb
          rcases Finset.mem_erase.mp hb with ⟨hba, hbin⟩
          exact (Finset.mem_insert.mp (hS hbin)).resolve_left hba
        have hdecomp : (S.erase a).sum id + a = n := by
          simpa only [Finset.sum_erase_add _ _ hm, id_eq] using hsum
        exact ⟨by omega, S.erase a, Tsub, by omega⟩
      · left
        refine ⟨S, ?_, hsum⟩
        intro b hb
        exact (Finset.mem_insert.mp (hS hb)).resolve_left (by rintro rfl; exact hm hb)
    · rintro (⟨S, hS, hsum⟩ | ⟨hn, S, hS, hsum⟩)
      · exact ⟨S, hS.trans (subset_insert _ _), hsum⟩
      · have hna : a ∉ S := fun h ↦ ha (hS h)
        refine ⟨insert a S, Finset.insert_subset_insert _ hS, ?_⟩
        rw [Finset.sum_insert hna, id_eq, hsum]
        omega

  have mask_testBit_iff (l : List ℕ) (hl : l.Nodup) (n : ℕ) :
      (mask l).testBit n = true ↔ hasSubsetSum l.toFinset n := by
    induction l generalizing n with
    | nil =>
        simp only [mask_nil, List.toFinset_nil, hasSubsetSum, Finset.subset_empty,
          exists_eq_left, Finset.sum_empty]
        cases n <;> simp [Nat.testBit_succ]
    | cons a l ih =>
        obtain ⟨ha, hnd⟩ := List.nodup_cons.mp hl
        have hnot : a ∉ l.toFinset := by simpa using ha
        simp only [mask_cons, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq, ih hnd, List.toFinset_cons]
        exact (has_subset_sum_insert hnot).symm

  have shift_and_zero_of_distinct {a : ℕ} {l : List ℕ} (hl : l.Nodup) (ha : a ∉ l.toFinset)
      (h : distinctSums (insert a l.toFinset)) :
      mask l &&& (mask l <<< a) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro n
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases hb : ((mask l).testBit n && (decide (a ≤ n) && (mask l).testBit (n - a))) = true
    · have hb' : (mask l).testBit n = true ∧ a ≤ n ∧ (mask l).testBit (n - a) = true := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using hb
      obtain ⟨h0, han, h2⟩ := hb'
      obtain ⟨S, hS, hsumS⟩ := (mask_testBit_iff l hl n).mp h0
      obtain ⟨T, hT, hsumT⟩ := (mask_testBit_iff l hl (n - a)).mp h2
      have hna : a ∉ T := fun h' ↦ ha (hT h')
      have hsum : (insert a T).sum id = n := by
        rw [Finset.sum_insert hna, id_eq, hsumT]
        omega
      have he := h S (hS.trans (subset_insert _ _)) (insert a T)
        (Finset.insert_subset_insert _ hT) (hsumS.trans hsum.symm)
      exact False.elim (ha (hS (he ▸ Finset.mem_insert_self a T)))
    · exact Bool.eq_false_iff.mpr hb

  have search_complete (weight : ℕ ↪ ℕ) {R : Finset ℕ} {l : List ℕ} {b : ℕ}
      (hR : ∀ x ∈ R, 0 < x ∧ x ≤ b) (hl : l.Nodup)
      (hD : Disjoint (R.map weight) l.toFinset)
      (h : distinctSums (R.map weight ∪ l.toFinset)) :
      search weight R.card b (mask l) = true := by
    induction b generalizing R l with
    | zero =>
      have hE : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha => by
        obtain ⟨h₀, h₁⟩ := hR a ha
        omega
      simp [hE, search_zero_k]
    | succ b ih =>
      cases hcard : R.card with
      | zero => simp [search_zero_k]
      | succ k =>
        by_cases hb : b + 1 ∈ R
        · have hbL : weight (b + 1) ∉ l.toFinset := fun hx =>
            (Finset.disjoint_left.mp hD) (Finset.mem_map_of_mem _ hb) hx
          have hnd : (weight (b + 1) :: l).Nodup :=
            List.nodup_cons.mpr ⟨by simpa using hbL, hl⟩
          have htail : ∀ x ∈ R.erase (b + 1), 0 < x ∧ x ≤ b := by
            intro x hx
            obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
            obtain ⟨h₀, h₁⟩ := hR x hmem
            exact ⟨h₀, by omega⟩
          have hdis : Disjoint ((R.erase (b + 1)).map weight)
              (weight (b + 1) :: l).toFinset := by
            rw [List.toFinset_cons, Finset.map_erase, Finset.disjoint_right]
            intro x hx
            obtain rfl | hm := Finset.mem_insert.mp hx
            · exact Finset.notMem_erase _ _
            · exact fun hr => (Finset.disjoint_left.mp hD) (Finset.mem_of_mem_erase hr) hm
          have hunion : (R.erase (b + 1)).map weight ∪ (weight (b + 1) :: l).toFinset =
              R.map weight ∪ l.toFinset := by
            rw [List.toFinset_cons, Finset.map_erase, Finset.union_insert,
              ← Finset.insert_union, Finset.insert_erase (Finset.mem_map_of_mem _ hb)]
          have hrec := ih htail hnd hdis (hunion.symm ▸ h)
          have herase : (R.erase (b + 1)).card = k := by
            rw [Finset.card_erase_of_mem hb, hcard]
            omega
          rw [herase, mask_cons] at hrec
          have hprefix : insert (weight (b + 1)) l.toFinset ⊆ R.map weight ∪ l.toFinset := by
            refine Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _
              (Finset.mem_map_of_mem _ hb), Finset.subset_union_right⟩
          have htest := shift_and_zero_of_distinct hl hbL (distinct_mono hprefix h)
          simp [search_succ, htest, hrec]
        · have htail : ∀ x ∈ R, 0 < x ∧ x ≤ b := by
            intro x hx
            obtain ⟨h₀, h₁⟩ := hR x hx
            have hne : x ≠ b + 1 := fun he => hb (he ▸ hx)
            exact ⟨h₀, by omega⟩
          have hrec := ih htail hl hD h
          rw [hcard] at hrec
          simp [search_succ, hrec]

  have sum_map_add (A : Finset ℕ) (offset : ℕ) :
      (A.map (addWeight offset)).sum id = A.sum id + A.card * offset := by
    rw [Finset.sum_map]
    change (∑ x ∈ A, (x + offset)) = A.sum id + A.card * offset
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, id_eq, Nat.cast_id]

  have sum_lt_of_card_lt {r s m n c : ℕ} (hr : r < c) (hmn : m < n) :
      r + m * c < s + n * c := by
    calc
      r + m * c < c + m * c := Nat.add_lt_add_right hr _
      _ = (m + 1) * c := by ring
      _ ≤ n * c := Nat.mul_le_mul_right _ hmn
      _ ≤ s + n * c := Nat.le_add_left _ _

  -- Adding a large common offset encodes cardinality together with each sum.
  have shifted_distinct {A : Finset ℕ} {offset : ℕ}
      (hsmall : ∀ S ⊆ A, S.sum id < offset) (hA : pseudoDistinct A) :
      distinctSums (A.map (addWeight offset)) := by
    intro S hS T hT he
    obtain ⟨S', hS', rfl⟩ := Finset.subset_map_iff.mp hS
    obtain ⟨T', hT', rfl⟩ := Finset.subset_map_iff.mp hT
    rw [sum_map_add, sum_map_add] at he
    have hc : S'.card = T'.card := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact (ne_of_lt (sum_lt_of_card_lt (hsmall S' hS') hlt)) he
      · exact (ne_of_lt (sum_lt_of_card_lt (hsmall T' hT') hgt)) he.symm
    rw [hc] at he
    have hsum : S'.sum id = T'.sum id := Nat.add_right_cancel he
    rw [hA S' hS' T' hT' hc hsum]

  have sum_lt_encoding_bound {A : Finset ℕ} {k B : ℕ}
      (hA : A ⊆ Icc 1 B) (hc : A.card = k) {S : Finset ℕ} (hS : S ⊆ A) :
      S.sum id < k * B + 1 := by
    refine Nat.lt_succ_of_le ?_
    calc
      S.sum id ≤ S.card * B :=
        Finset.sum_le_card_nsmul _ _ _ fun x hx => (Finset.mem_Icc.mp (hA (hS hx))).2
      _ ≤ k * B := Nat.mul_le_mul_right _ (hc ▸ Finset.card_le_card hS)

  -- For span bounds the smallest point is translated to 1 and forced into the prefix.
  have no_normalized_of_search_false (k B : ℕ)
      (hf : search (addWeight ((k + 1) * B + 1)) k B
        (mask [addWeight ((k + 1) * B + 1) 1]) = false)
      (A : Finset ℕ) (hA : A ⊆ Icc 1 B) (hc : A.card = k + 1) (h1 : 1 ∈ A) :
      ¬ pseudoDistinct A := by
    intro h
    let w := addWeight ((k + 1) * B + 1)
    let R := A.erase 1
    have hr : R.card = k := by
      rw [Finset.card_erase_of_mem h1, hc]
      omega
    have hb : ∀ x ∈ R, 0 < x ∧ x ≤ B := by
      intro x hx
      exact Finset.mem_Icc.mp (hA (Finset.mem_of_mem_erase hx))
    have hd : Disjoint (R.map w) [w 1].toFinset := by
      simp [R, Finset.map_erase]
    have he : R.map w ∪ [w 1].toFinset = A.map w := by
      rw [List.toFinset_cons, List.toFinset_nil, Finset.union_insert, Finset.union_empty]
      change insert (w 1) ((A.erase 1).map w) = A.map w
      rw [Finset.map_erase, Finset.insert_erase (Finset.mem_map_of_mem _ h1)]
    have h' := search_complete w hb (by simp : [w 1].Nodup) hd
      (he.symm ▸ shifted_distinct (fun S hS => sum_lt_encoding_bound hA hc hS) h)
    rw [hr] at h'
    exact Bool.false_ne_true (hf.symm.trans h')

  have pseudo_map_add_iff (A : Finset ℕ) (b : ℕ) :
      pseudoDistinct (A.map (addWeight b)) ↔ pseudoDistinct A := by
    constructor
    · intro h S hS T hT hc he
      apply Finset.map_injective (addWeight b)
      apply h _ (Finset.map_subset_map.mpr hS) _ (Finset.map_subset_map.mpr hT)
      · simpa using hc
      · rw [sum_map_add, sum_map_add, he, hc]
    · intro h S hS T hT hc he
      obtain ⟨S', hS', rfl⟩ := Finset.subset_map_iff.mp hS
      obtain ⟨T', hT', rfl⟩ := Finset.subset_map_iff.mp hT
      have hc' : S'.card = T'.card := by simpa using hc
      rw [sum_map_add, sum_map_add, hc'] at he
      have hsum : S'.sum id = T'.sum id := Nat.add_right_cancel he
      rw [h S' hS' T' hT' hc' hsum]

  -- Translate an arbitrary interval so that its first point becomes 1.
  have obstruction_on_interval {k B : ℕ}
      (h : ∀ A : Finset ℕ, A ⊆ Icc 1 (B + 1) → A.card = k → 1 ∈ A → ¬ pseudoDistinct A)
      (A : Finset ℕ) (lo : ℕ) (hlo : lo ∈ A) (hA : A ⊆ Icc lo (lo + B))
      (hc : A.card = k) : ¬ pseudoDistinct A := by
    let f : ℕ → ℕ := fun x => x - lo + 1
    let C := A.image f
    have hi : Set.InjOn f (↑A : Set ℕ) := by
      intro x hx y hy he
      have hxl := (Finset.mem_Icc.mp (hA hx)).1
      have hyl := (Finset.mem_Icc.mp (hA hy)).1
      dsimp [f] at he
      omega
    have hC : C ⊆ Icc 1 (B + 1) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxl, hxu⟩ := Finset.mem_Icc.mp (hA hx)
      apply Finset.mem_Icc.mpr
      dsimp [f]
      omega
    have hC1 : 1 ∈ C := Finset.mem_image.mpr ⟨lo, hlo, by simp [f]⟩
    have heq : C.map (addWeight lo) = A.map (addWeight 1) := by
      rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
      refine Finset.image_congr fun x hx => ?_
      obtain ⟨hxl, _⟩ := Finset.mem_Icc.mp (hA hx)
      change x - lo + 1 + lo = x + 1
      omega
    have hCcard : C.card = k := (Finset.card_image_of_injOn hi).trans hc
    intro hP
    apply h C hC hCcard hC1
    rw [← pseudo_map_add_iff C lo, heq, pseudo_map_add_iff]
    exact hP

  rcases hkB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact obstruction_on_interval (no_normalized_of_search_false 3 4 (by decide +kernel))
      A lo hlo hA hc
  · exact obstruction_on_interval (no_normalized_of_search_false 4 7 (by decide +kernel))
      A lo hlo hA hc
  · exact obstruction_on_interval (no_normalized_of_search_false 5 13 (by decide +kernel))
      A lo hlo hA hc
  · exact obstruction_on_interval (no_normalized_of_search_false 6 22 (by decide +kernel))
      A lo hlo hA hc

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem second_large {A : Finset ℕ} (ha : A ⊆ Icc 1 160) (hc : A.card = 9)
    (hm : ∃ a ∈ A, 157 ≤ a) (hd : ∀ S ⊆ A, ∀ T ⊆ A, S.sum id = T.sum id → S = T)
    (hs : 511 ≤ A.sum id) (hq : 87381 ≤ ∑ a ∈ A, a ^ 2) :
    103 ≤ (A.orderIsoOfFin hc (7 : Fin 9)).val := by
  let distance : ℕ → ℕ := fun
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 4
    | 4 => 7
    | 5 => 13
    | 6 => 22
    | _ => 23

  let DistinctSums (A : Finset ℕ) : Prop :=
    ∀ S ⊆ A, ∀ T ⊆ A, S.sum id = T.sum id → S = T

  have distinct_mono {A B : Finset ℕ} (h : DistinctSums B) (hAB : A ⊆ B) :
      DistinctSums A :=
    fun S hS T hT hsum => h S (hS.trans hAB) T (hT.trans hAB) hsum

  have interval_distance (f : Fin 9 → ℕ) (hf : StrictAnti f)
      (hd : DistinctSums (Finset.univ.image f)) (i j : Fin 9) (hij : i ≤ j)
      (hshort : j.val - i.val ≤ 6) : f j + distance (j.val - i.val) ≤ f i := by
    let k := j.val - i.val
    have hanti : f j ≤ f i := hf.antitone hij
    have hspec : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
      change j.val - i.val ≤ 6 at hshort
      dsimp [k]
      omega
    have span (B : ℕ) (hB : B + 1 = distance k)
        (hcb : (k + 1 = 4 ∧ B = 3) ∨ (k + 1 = 5 ∧ B = 6) ∨
          (k + 1 = 6 ∧ B = 12) ∨ (k + 1 = 7 ∧ B = 21)) :
        f j + distance k ≤ f i := by
      by_contra! h
      let C := (Icc i j).image f
      have hCcard : C.card = k + 1 := by
        rw [Finset.card_image_of_injOn hf.injective.injOn, Fin.card_Icc]
        change j.val + 1 - i.val = j.val - i.val + 1
        have hval : i.val ≤ j.val := hij
        omega
      have hjC : f j ∈ C := Finset.mem_image.mpr ⟨j, mem_Icc.mpr ⟨hij, le_rfl⟩, rfl⟩
      have hbound : C ⊆ Icc (f j) (f j + B) := by
        intro a ha
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hit, htj⟩ := mem_Icc.mp ht
        have hle := hf.antitone hit
        exact mem_Icc.mpr ⟨hf.antitone htj, by omega⟩
      have hsub : C ⊆ Finset.univ.image f := Finset.image_subset_image (subset_univ _)
      exact span_certificate (k + 1) B hcb C (f j) hjC hbound hCcard
        (fun S hS T hT _ hst => hd S (hS.trans hsub) T (hT.trans hsub) hst)
    change f j + distance k ≤ f i
    rcases hspec with h | h | h | h | h | h | h
    · simpa [h, distance] using hanti
    · have hij' : i < j := by change i.val < j.val; dsimp [k] at h; omega
      simpa [h, distance] using Nat.succ_le_of_lt (hf hij')
    · let t : Fin 9 := ⟨i.val + 1, by dsimp [k] at h; omega⟩
      have hit : i < t := by change i.val < i.val + 1; omega
      have htj : t < j := by change i.val + 1 < j.val; dsimp [k] at h; omega
      have h₁ := hf hit
      have h₂ := hf htj
      simp only [h, distance]
      omega
    · exact span 3 (by simp [h, distance]) (by simp [h])
    · exact span 6 (by simp [h, distance]) (by simp [h])
    · exact span 12 (by simp [h, distance]) (by simp [h])
    · exact span 21 (by simp [h, distance]) (by simp [h])

  have all_distances (f : Fin 9 → ℕ) (hf : StrictAnti f)
      (hd : DistinctSums (Finset.univ.image f)) (i j : Fin 9) (hij : i ≤ j) :
      f j + distance (j.val - i.val) ≤ f i := by
    by_cases hs : j.val - i.val ≤ 6
    · exact interval_distance f hf hd i j hij hs
    · let t : Fin 9 := ⟨i.val + 6, by omega⟩
      have hit : i ≤ t := by change i.val ≤ i.val + 6; omega
      have htj : t < j := by change i.val + 6 < j.val; omega
      have hval : t.val - i.val = 6 := by change i.val + 6 - i.val = 6; omega
      have hstep := interval_distance f hf hd i t hit (by omega)
      have hlt := hf htj
      have hcases : j.val - i.val = 7 ∨ j.val - i.val = 8 := by omega
      rw [hval, show distance 6 = 22 from rfl] at hstep
      rcases hcases with hd | hd <;> rw [hd] <;> change f j + 23 ≤ f i <;> omega

  let GapList (xs : List ℕ) : Prop :=
    List.rec (motive := fun _ => Prop) True
      (fun x xs ih => (∀ i (hi : i < xs.length), xs[i] + distance (i + 1) ≤ x) ∧ ih) xs

  have gapList_ofFn {n : ℕ} (f : Fin n → ℕ)
      (h : ∀ i j : Fin n, i ≤ j → f j + distance (j.val - i.val) ≤ f i) :
      GapList (List.ofFn f) := by
    induction n with
    | zero => simp [GapList]
    | succ n ih =>
      rw [List.ofFn_succ]
      constructor
      · intro i hi
        simp only [List.length_ofFn] at hi
        simpa only [List.getElem_ofFn, Fin.val_succ, Fin.val_zero, Nat.sub_zero] using
          h 0 (Fin.succ ⟨i, hi⟩) (Fin.zero_le _)
      · apply ih
        intro i j hij
        have hs : i.succ ≤ j.succ := by
          change i.val ≤ j.val at hij
          change i.val + 1 ≤ j.val + 1
          omega
        simpa only [Fin.val_succ, Nat.add_sub_add_right] using h i.succ j.succ hs

  let capped (xs cs : List ℕ) : Prop :=
    List.rec (motive := fun _ => List ℕ → Prop)
      (fun cs => match cs with | [] => True | _ :: _ => False)
      (fun x _ ih cs => match cs with | [] => False | c :: cs => x ≤ c ∧ ih cs) xs cs

  let lowerCaps (x i : ℕ) (cs : List ℕ) : List ℕ :=
    List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
      (fun c _ ih i => min c (x - distance i) :: ih (i + 1)) cs i

  have lowerCaps_ok {xs cs : List ℕ} (hcap : capped xs cs) (x i : ℕ)
      (hgap : ∀ j (hj : j < xs.length), xs[j] + distance (i + j) ≤ x) :
      capped xs (lowerCaps x i cs) := by
    induction xs generalizing cs i with
    | nil => cases cs <;> simp_all [capped, lowerCaps]
    | cons y ys ih =>
      cases cs with
      | nil => exact False.elim hcap
      | cons c cs =>
        have htop : y + distance i ≤ x := by
          have h0 := hgap 0 (by simp)
          change y + distance (i + 0) ≤ x at h0
          simpa only [Nat.add_zero] using h0
        refine ⟨le_min hcap.1 (by omega), ih hcap.2 (i + 1) ?_⟩
        intro j hj
        have h := hgap (j + 1) (by simpa using hj)
        have heq : i + (j + 1) = i + 1 + j := by omega
        simpa only [List.getElem_cons_succ, heq] using h

  have cap_moments {xs cs : List ℕ} (hcap : capped xs cs) :
      xs.sum ≤ cs.sum ∧ (xs.map (fun x => x ^ 2)).sum ≤ (cs.map (fun x => x ^ 2)).sum := by
    induction xs generalizing cs with
    | nil => cases cs <;> simp
    | cons x xs ih =>
      cases cs with
      | nil => exact False.elim hcap
      | cons c cs =>
        obtain ⟨hs, hsq⟩ := ih hcap.2
        exact ⟨Nat.add_le_add hcap.1 hs, Nat.add_le_add (Nat.pow_le_pow_left hcap.1 2) hsq⟩

  let subsetMask (xs : List ℕ) : ℕ :=
    xs.foldr (fun a bits => bits ||| (bits <<< a)) 1

  have testBit_subsetMask {xs : List ℕ} (hn : xs.Nodup) (n : ℕ) :
      (subsetMask xs).testBit n = true → ∃ S ⊆ xs.toFinset, S.sum id = n := by
    induction xs generalizing n with
    | nil =>
      intro h
      have hzero : n = 0 := by
        cases n with
        | zero => rfl
        | succ n => simp [subsetMask, Nat.testBit_succ] at h
      exact ⟨∅, by simp, by simp [hzero]⟩
    | cons x xs ih =>
      rw [List.nodup_cons] at hn
      have hx : x ∉ xs.toFinset := by simpa using hn.1
      change ((subsetMask xs) ||| ((subsetMask xs) <<< x)).testBit n = true → _
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.toFinset_cons]
      rintro (h | ⟨hle, h⟩)
      · obtain ⟨S, hS, rfl⟩ := ih hn.2 n h
        exact ⟨S, hS.trans (subset_insert _ _), rfl⟩
      · obtain ⟨S, hS, hs⟩ := ih hn.2 (n - x) h
        refine ⟨insert x S, insert_subset_insert _ hS, ?_⟩
        rw [sum_insert (fun hm => hx (hS hm)), id_eq, hs]
        omega

  have no_mask_overlap {xs : List ℕ} (hn : xs.Nodup) {x : ℕ}
      (hx : x ∉ xs.toFinset) (hd : DistinctSums (insert x xs.toFinset)) :
      subsetMask xs &&& (subsetMask xs <<< x) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases hb : ((subsetMask xs).testBit i && (decide (x ≤ i) &&
        (subsetMask xs).testBit (i - x))) = true
    · obtain ⟨hS, _, hT⟩ : (subsetMask xs).testBit i = true ∧ x ≤ i ∧
          (subsetMask xs).testBit (i - x) = true := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using hb
      obtain ⟨S, hS, hs⟩ := testBit_subsetMask hn i hS
      obtain ⟨T, hT, ht⟩ := testBit_subsetMask hn (i - x) hT
      have hu : (insert x T).sum id = i := by
        rw [sum_insert (fun hm => hx (hT hm)), id_eq, ht]
        omega
      have he := hd S (hS.trans (subset_insert _ _)) _ (insert_subset_insert _ hT) (hs.trans hu.symm)
      exact False.elim (hx (hS (he ▸ mem_insert_self x T)))
    · exact Bool.eq_false_iff.mpr hb

  let scan (sufficient accept : ℕ → Bool) (c : ℕ) : Bool :=
    Nat.rec false (fun x ih => if sufficient (x + 1) then accept (x + 1) || ih else false) c

  have scan_complete (sufficient accept : ℕ → Bool) {x c : ℕ}
      (hx : 0 < x) (hxc : x ≤ c) (hs : ∀ y ≥ x, sufficient y = true)
      (ha : accept x = true) : scan sufficient accept c = true := by
    induction c with
    | zero => omega
    | succ c ih =>
      simp only [scan, hs (c + 1) hxc, if_true, Bool.or_eq_true]
      by_cases he : x = c + 1
      · exact Or.inl (he ▸ ha)
      · exact Or.inr (ih (by omega))

  let sufficient (cs : List ℕ) (s q x : ℕ) : Bool :=
    let next := lowerCaps x 1 cs
    decide (511 ≤ s + x + next.sum) &&
      decide (87381 ≤ q + x ^ 2 + (next.map (fun y => y ^ 2)).sum)

  let walk (fuel : ℕ) (caps : List ℕ) (bits s q : ℕ) : Bool :=
    Nat.rec (motive := fun _ => List ℕ → ℕ → ℕ → ℕ → Bool)
      (fun caps _ _ _ => match caps with | [] => true | _ :: _ => false)
      (fun _ ih caps bits s q =>
        match caps with
        | [] => true
        | c :: cs => scan (sufficient cs s q) (fun x =>
            let shifted := bits <<< x
            (bits &&& shifted == 0) &&
              ih (lowerCaps x 1 cs) (bits ||| shifted) (s + x) (q + x ^ 2)) c)
      fuel caps bits s q

  have walk_complete {xs cs p : List ℕ} (s q : ℕ)
      (hcap : capped xs cs) (hgap : GapList xs)
      (hpos : ∀ x ∈ xs, 0 < x) (hn : (xs ++ p).Nodup)
      (hd : DistinctSums (xs ++ p).toFinset)
      (hs : 511 ≤ s + xs.sum) (hq : 87381 ≤ q + (xs.map (fun x => x ^ 2)).sum) :
      walk xs.length cs (subsetMask p) s q = true := by
    induction xs generalizing cs p s q with
    | nil => cases cs with
      | nil => rfl
      | cons _ _ => exact False.elim hcap
    | cons x xs ih =>
      cases cs with
      | nil => exact False.elim hcap
      | cons c cs =>
        rw [List.length_cons]
        dsimp only [walk]
        have hg (y : ℕ) (hy : x ≤ y) : capped xs (lowerCaps y 1 cs) :=
          lowerCaps_ok hcap.2 y 1 fun j hj => by
            rw [Nat.add_comm 1 j]
            exact (hgap.1 j hj).trans hy
        refine scan_complete (sufficient cs s q) (fun y =>
          let shifted := subsetMask p <<< y
          (subsetMask p &&& shifted == 0) &&
            walk xs.length (lowerCaps y 1 cs) (subsetMask p ||| shifted) (s + y) (q + y ^ 2))
          (hpos x (by simp)) hcap.1 ?_ ?_
        · intro y hy
          obtain ⟨hst, hqt⟩ := cap_moments (hg y hy)
          have hyq := Nat.pow_le_pow_left hy 2
          simp only [sufficient, Bool.and_eq_true, decide_eq_true_eq]
          simp only [List.sum_cons, List.map_cons] at hs hq
          exact ⟨by omega, by omega⟩
        · have hperm : (xs ++ x :: p).Perm ((x :: xs) ++ p) := List.perm_middle
          have hnd : (xs ++ x :: p).Nodup := hperm.nodup_iff.mpr hn
          have heq : (xs ++ x :: p).toFinset = ((x :: xs) ++ p).toFinset := by
            ext a
            simpa only [List.mem_toFinset] using hperm.mem_iff (a := a)
          have hprior : (x :: p).Nodup := hnd.sublist (List.sublist_append_right _ _)
          have hsub : insert x p.toFinset ⊆ ((x :: xs) ++ p).toFinset := by
            intro a ha
            rw [← List.toFinset_cons, List.mem_toFinset] at ha
            simpa only [← heq, List.mem_toFinset, List.mem_append] using Or.inr ha
          have hc := no_mask_overlap (List.nodup_cons.mp hprior).2 (x := x)
            (by simpa using (List.nodup_cons.mp hprior).1) (distinct_mono hd hsub)
          have hrec : walk xs.length (lowerCaps x 1 cs) (subsetMask (x :: p)) (s + x) (q + x ^ 2) = true := by
            apply ih (s + x) (q + x ^ 2) (hg x le_rfl) hgap.2
              (fun t ht => hpos t (List.mem_cons_of_mem _ ht)) hnd
            · rwa [heq]
            · simpa only [List.sum_cons, Nat.add_assoc] using hs
            · simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using hq
          change ((subsetMask p &&& (subsetMask p <<< x) == 0) &&
              walk xs.length (lowerCaps x 1 cs) (subsetMask (x :: p)) (s + x) (q + x ^ 2)) = true
          simp only [hc, beq_self_eq_true, Bool.true_and, hrec]

  have cap_replicate {xs : List ℕ} {b : ℕ} (hb : ∀ x ∈ xs, x ≤ b) :
      capped xs (List.replicate xs.length b) := by
    induction xs with
    | nil => simp [capped]
    | cons x xs ih =>
      exact ⟨hb x (by simp), ih fun a ha => hb a (List.mem_cons_of_mem _ ha)⟩

  let startCaps (m : ℕ) : List ℕ :=
    lowerCaps m 1 (102 :: lowerCaps 102 1 (List.replicate 7 160))

  let smallSecond (m : ℕ) : Bool :=
    walk 8 (startCaps m) (subsetMask [m]) m (m ^ 2)

  have smallSecond_157 : smallSecond 157 = false := by decide +kernel

  have smallSecond_158 : smallSecond 158 = false := by decide +kernel

  have smallSecond_159 : smallSecond 159 = false := by decide +kernel

  have smallSecond_160 : smallSecond 160 = false := by decide +kernel

  let e := A.orderIsoOfFin hc
  let f : Fin 9 → ℕ := fun i => (e i.rev).val
  have hf : StrictAnti f := fun _ _ hij => e.strictMono (Fin.rev_lt_rev.mpr hij)
  have hmem (i : Fin 9) : f i ∈ A := (e i.rev).property
  have hcover {a : ℕ} (h : a ∈ A) : ∃ i, f i = a := by
    obtain ⟨i, hi⟩ := e.surjective ⟨a, h⟩
    exact ⟨i.rev, by simpa [f] using congrArg Subtype.val hi⟩
  have himage : univ.image f = A := by
    ext a
    constructor
    · intro hi
      obtain ⟨i, _, rfl⟩ := mem_image.mp hi
      exact hmem i
    · intro hx
      obtain ⟨i, rfl⟩ := hcover hx
      exact mem_image_of_mem _ (mem_univ _)
  have hgap : GapList (List.ofFn f) := gapList_ofFn f (all_distances f hf (himage.symm ▸ hd))
  have hnd : (List.ofFn f).Nodup := List.nodup_ofFn.mpr hf.injective
  have hset : (List.ofFn f).toFinset = A := by
    ext a
    simp only [List.mem_toFinset, List.mem_ofFn]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hmem i, hcover⟩
  have hval : (↑(List.ofFn f) : Multiset ℕ) = A.val := by
    rw [← hset]
    change (↑(List.ofFn f) : Multiset ℕ) = (↑(List.ofFn f) : Multiset ℕ).dedup
    have hn' : (↑(List.ofFn f) : Multiset ℕ).Nodup := by exact hnd
    exact (Multiset.dedup_eq_self.mpr hn').symm
  have hsum : (List.ofFn f).sum = A.sum id := by
    change (↑(List.ofFn f) : Multiset ℕ).sum = (A.val.map id).sum
    rw [hval, Multiset.map_id]
  have hsq : ((List.ofFn f).map (fun a => a ^ 2)).sum = ∑ a ∈ A, a ^ 2 := by
    change ((↑((List.ofFn f).map (fun a => a ^ 2)) : Multiset ℕ)).sum =
      (A.val.map (fun a => a ^ 2)).sum
    rw [← Multiset.map_coe, hval]
  have hlower : 157 ≤ f 0 := by
    obtain ⟨a, ha, hmin⟩ := hm
    obtain ⟨i, rfl⟩ := hcover ha
    exact hmin.trans (hf.antitone (Fin.zero_le i))
  have hupper : f 0 ≤ 160 := (mem_Icc.mp (ha (hmem 0))).2
  change 103 ≤ f 1
  by_contra! hsmall
  have hsmall' : f 1 ≤ 102 := by omega
  let xs := List.ofFn (fun i : Fin 8 => f i.succ)
  let ys := List.ofFn (fun i : Fin 7 => f i.succ.succ)
  have hxs : List.ofFn f = f 0 :: xs := by rw [List.ofFn_succ]
  have hys : xs = f 1 :: ys := by simp [xs, ys, List.ofFn_succ]
  have hcapLast : capped ys (List.replicate 7 160) := by
    simpa only [ys, List.length_ofFn] using cap_replicate (b := 160) (xs := ys) (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact (mem_Icc.mp (ha (hmem i.succ.succ))).2)
  rw [hxs] at hgap hnd hset hsum hsq
  have hxgap : GapList (f 1 :: ys) := hys ▸ hgap.2
  have hmid : capped xs (102 :: lowerCaps 102 1 (List.replicate 7 160)) := by
    rw [hys]
    have htail : capped ys (lowerCaps 102 1 (List.replicate 7 160)) := by
      refine lowerCaps_ok (xs := ys) (cs := List.replicate 7 160) hcapLast 102 1 ?_
      intro j hj
      rw [Nat.add_comm 1 j]
      exact (hxgap.1 j hj).trans hsmall'
    exact ⟨hsmall', htail⟩
  have hcap : capped xs (startCaps (f 0)) := by
    have htail : capped xs (lowerCaps (f 0) 1 (102 :: lowerCaps 102 1 (List.replicate 7 160))) := by
      refine lowerCaps_ok (xs := xs) (cs := 102 :: lowerCaps 102 1 (List.replicate 7 160)) hmid (f 0) 1 ?_
      intro j hj
      rw [Nat.add_comm 1 j]
      exact hgap.1 j hj
    exact htail
  have hp : (xs ++ [f 0]).Perm (f 0 :: xs) := List.perm_middle
  have heq : (xs ++ [f 0]).toFinset = A := by
    rw [← hset]
    ext x
    simpa only [List.mem_toFinset] using hp.mem_iff (a := x)
  have hvalid : walk xs.length (startCaps (f 0)) (subsetMask [f 0]) (f 0) ((f 0) ^ 2) = true := by
    have hpos (x : ℕ) (hx : x ∈ xs) : 0 < x := by
      have hax : x ∈ A := hset ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ hx)
      exact (mem_Icc.mp (ha hax)).1
    have hdis : DistinctSums (xs ++ [f 0]).toFinset := by rwa [heq]
    refine walk_complete (xs := xs) (cs := startCaps (f 0)) (p := [f 0])
      (f 0) ((f 0) ^ 2) hcap hgap.2 hpos (hp.nodup_iff.mpr hnd) hdis ?_ ?_
    · change 511 ≤ (f 0 :: xs).sum
      rwa [hsum]
    · change 87381 ≤ ((f 0 :: xs).map (fun x => x ^ 2)).sum
      rwa [hsq]
  have htrue : smallSecond (f 0) = true := by
    have hlen : xs.length = 8 := List.length_ofFn
    simpa only [smallSecond, hlen] using hvalid
  have hmCases : f 0 = 157 ∨ f 0 = 158 ∨ f 0 = 159 ∨ f 0 = 160 := by omega
  have hfalse : smallSecond (f 0) = false := by
    rcases hmCases with hx | hx | hx | hx
    · exact hx.symm ▸ smallSecond_157
    · exact hx.symm ▸ smallSecond_158
    · exact hx.symm ▸ smallSecond_159
    · exact hx.symm ▸ smallSecond_160
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

/-- Maxima 157 and 158 after eliminating second-largest elements at most 102. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 158 → (∃ x ∈ A, 157 ≤ x) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (103 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Maxima 159 and 160 after eliminating second-largest elements at most 102. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → (∃ x ∈ A, 159 ≤ x) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (103 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1.H2 := by
  classical
  intro hl hr A ha hm hc hq hs _
  by_contra hw
  have hd : ∀ S ⊆ A, ∀ T ⊆ A, S.sum id = T.sum id → S = T := by
    intro S hS T hT hst
    by_contra hne
    exact hw ⟨S, hS, T, hT, hne, hst⟩
  let e := A.orderIsoOfFin hc
  have h7 : 103 ≤ (e (7 : Fin 9)).val := second_large ha hc hm hd hs hq
  have hlt : (e (7 : Fin 9)).val < (e (8 : Fin 9)).val := e.strictMono (by decide)
  have hf : ({(e (7 : Fin 9)).val, (e (8 : Fin 9)).val} : Finset ℕ) ⊆
      A.filter (103 ≤ ·) := by
    intro a h
    obtain rfl | h := mem_insert.mp h
    · exact mem_filter.mpr ⟨(e (7 : Fin 9)).property, h7⟩
    · have he := mem_singleton.mp h
      subst a
      exact mem_filter.mpr ⟨(e (8 : Fin 9)).property, h7.trans hlt.le⟩
  have hfcard := card_le_card hf
  rw [card_insert_of_notMem (by simpa only [mem_singleton] using hlt.ne), card_singleton] at hfcard
  by_cases hlarge : ∃ x ∈ A, 159 ≤ x
  · exact hw (hr A ha hlarge hc hq hs hfcard)
  · have hsml : A ⊆ Icc 1 158 := by
      intro x hx
      have hx' := mem_Icc.mp (ha hx)
      have hlt : ¬ 159 ≤ x := fun h => hlarge ⟨x, hx, h⟩
      exact mem_Icc.mpr ⟨hx'.1, by omega⟩
    exact hw (hl A hsml hm hc hq hs hfcard)



end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1

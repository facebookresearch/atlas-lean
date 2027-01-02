/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PermutationGroupBaseDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Set.List
import Mathlib.GroupTheory.OrderOfElement

/-!
# PERMUTATION GROUP BASE belongs to NP

The certificate for `permutationGroupBase_mem_NP` lists the points of a proposed base, each with
permutations that serve as coset representatives for its step in the chain of point stabilizers.
The verifier sifts a permutation through the levels: at each level it divides by a representative
that has the same image of the base point. It checks that every input generator and every product of
two representatives sifts to the identity. When these checks and the shape checks on the levels
pass, the identity is the only element of the generated group that fixes every proposed base point.

For an empty generator list the group is trivial and the verifier only checks the bound. In a
well-formed instance with a nonempty generator list, the degree is the length of a generator, so it
is at most the length of the instance's encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PermutationGroupBase

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
private abbrev Images := List ℕ
-- A base point with its coset representatives, as permutations and as image lists.
private abbrev Level (n : ℕ) := Fin n × List (Perm n)
private abbrev RawLevel := ℕ × List Images

/-! ### The verifier -/

-- Divide `p` by the first representative that agrees with it at the base point. If no
-- representative does, the result is the empty list.
private def step (p : Images) (l : RawLevel) : Images :=
  ((l.2.filter fun t => decide (t.getD l.1 0 = p.getD l.1 0)).map fun t =>
    p.map fun x => t.idxOf x).headD []

private def sift (c : List RawLevel) (p : Images) : Images := c.foldl step p

-- For a duplicate-free list `D`, the test that `p` is a rearrangement of `D`.
private def isPerm (D p : Images) : Bool :=
  decide (p.length = D.length) && D.all fun x => decide (x ∈ p)

-- For `D = [0, ..., n - 1]`: the base point is a letter, the representatives are image lists of
-- permutations, and the identity is one of them and the only one that fixes the base point.
private def okLevel (D : Images) (l : RawLevel) : Bool :=
  decide (l.1 ∈ D) && decide (D ∈ l.2) && l.2.all fun t =>
    isPerm D t && (!decide (t.getD l.1 0 = l.1) || decide (t = D))

-- Every level passes `okLevel`, the representatives of later levels fix the base points of earlier
-- ones, and the product of any two representatives sifts to the identity.
private def okChain (D : Images) (c : List RawLevel) : Bool :=
  c.all (okLevel D) &&
    decide (c.Pairwise fun l m => (m.2.all fun t => decide (t.getD l.1 0 = l.1)) = true) &&
    (c.flatMap fun l => l.2).all fun s => (c.flatMap fun l => l.2).all fun t =>
      decide (sift c (t.map fun x => s.getD x 0) = D)

-- The test of a certificate. When the first generator exists and has length `n`, `D` is the list
-- `[0, ..., n - 1]`.
private def check (a : PermutationGroupBaseInstance × List RawLevel) : Bool :=
  let D := List.range (a.1.2.1.headD []).length
  (decide (0 < a.1.2.2) && decide (a.1.2.2 ≤ a.1.1)) && (a.1.2.1.isEmpty ||
    (decide (a.2.length ≤ a.1.2.2) && okChain D a.2 && a.1.2.1.all fun g =>
      decide (g.length = a.1.1) && isPerm D g && decide (sift a.2 g = D)))

private theorem step_bound (p : Images) (l : RawLevel) {M : ℕ}
    (hl : ∀ t ∈ l.2, t.length ≤ M) :
    (step p l).length ≤ p.length ∧ ∀ x ∈ step p l, (bitEncode x).length ≤ M := by
  unfold step
  cases h : l.2.filter fun t => decide (t.getD l.1 0 = p.getD l.1 0) with
  | nil => simp
  | cons t T =>
    have ht : t ∈ l.2 := List.mem_of_mem_filter (h ▸ List.mem_cons_self)
    simp only [List.map_cons, List.headD_cons, List.length_map, le_refl, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, true_and]
    intro x _
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (List.idxOf_le_length.trans (hl t ht))

private theorem polyRaw_sift : PolyRaw fun a : Images × List RawLevel => sift a.2 a.1 := by
  refine PolyRaw.foldl (f := fun a => step a.1 a.2) (by unfold step; fun_prop)
    (.X * (2 * .X + 1)) fun p c => ?_
  have key (M : ℕ) (c : List RawLevel) (hc : ∀ l ∈ c, ∀ t ∈ l.2, t.length ≤ M) (p : Images)
      (hp : ∀ x ∈ p, (bitEncode x).length ≤ M) :
      (c.foldl step p).length ≤ p.length ∧ ∀ x ∈ c.foldl step p, (bitEncode x).length ≤ M := by
    induction c generalizing p with
    | nil => exact ⟨le_rfl, hp⟩
    | cons l c ih =>
      have h := step_bound p l (hc l (by simp))
      have h' := ih (fun l hl => hc l (by simp [hl])) _ h.2
      exact ⟨h'.1.trans h.1, h'.2⟩
  have hM := PolyRaw.length_encode_prod (p, c)
  obtain ⟨h₁, h₂⟩ := key (bitEncode (p, c)).length c
    (fun l hl t ht => by
      have h₁ := PolyRaw.length_le_encode_list t
      have h₂ := PolyRaw.length_encode_mem_le ht
      have h₃ := PolyRaw.length_encode_snd_le l
      have h₄ := PolyRaw.length_encode_mem_le hl
      dsimp only at hM
      omega) p
    (fun x hx => by have := PolyRaw.length_encode_mem_le hx; dsimp only at hM; omega)
  refine (PolyRaw.length_encode_list_le _ _ h₂).trans ?_
  have := PolyRaw.length_le_encode_list p
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  exact Nat.mul_le_mul_right _ (by dsimp only at hM; omega)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  have hs {α : Type} [BitstringEncoding α] {f : α → List RawLevel} {g : α → Images}
      (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => sift (f a) (g a) :=
    (hg.pair hf).comp polyRaw_sift
  have hp {α : Type} [BitstringEncoding α] {f : α → List RawLevel} (hf : PolyRaw f) :
      PolyRaw fun a => decide ((f a).Pairwise fun l m =>
        (m.2.all fun t => decide (t.getD l.1 0 = l.1)) = true) :=
    PolyRaw.listPairwise (R := fun _ l m => m.2.all fun t => decide (t.getD l.1 0 = l.1)) hf
      (by fun_prop)
  unfold check okChain okLevel isPerm
  fun_prop (disch := assumption)

/-! ### Image lists of permutations -/

private def images {n : ℕ} (g : Perm n) : Images := List.ofFn fun x => (g x).val

private theorem images_getD {n : ℕ} (g : Perm n) (x : Fin n) : (images g).getD x 0 = g x := by
  simp [images, List.getD_eq_getElem?_getD]

private theorem images_injective {n : ℕ} : Function.Injective (images (n := n)) := fun g h e =>
  Equiv.ext fun x => Fin.ext (by rw [← images_getD, e, images_getD])

private theorem images_one (n : ℕ) : images (1 : Perm n) = List.range n := by
  apply List.ext_getElem <;> simp [images]

private theorem images_eq_range {n : ℕ} {g : Perm n} : images g = List.range n ↔ g = 1 := by
  rw [← images_one, images_injective.eq_iff]

private theorem images_mul {n : ℕ} (g h : Perm n) :
    (images h).map (fun x => (images g).getD x 0) = images (g * h) := by
  change List.map _ (List.ofFn _) = _
  rw [List.map_ofFn]
  exact congrArg _ (funext fun x => images_getD g (h x))

private theorem images_perm {n : ℕ} (g : Perm n) : (images g).Perm (List.range n) := by
  have h := Equiv.Perm.ofFn_comp_perm g fun x : Fin n => x.val
  exact h.trans (.of_eq (images_one n))

private theorem images_div {n : ℕ} (g h : Perm n) :
    (images h).map (fun x => (images g).idxOf x) = images (g⁻¹ * h) := by
  change List.map _ (List.ofFn _) = _
  rw [List.map_ofFn]
  refine congrArg _ (funext fun x => ?_)
  have hd : (images g).Nodup := (images_perm g).nodup_iff.mpr List.nodup_range
  have hl : (g⁻¹ (h x)).val < (images g).length := by simp [images]
  have h := hd.idxOf_getElem _ hl
  simpa [images] using h

private theorem isPerm_iff {n : ℕ} {p : Images} :
    isPerm (List.range n) p = true ↔ p ∈ Set.range (images (n := n)) := by
  simp only [isPerm, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl, h⟩
    have hp := (List.subperm_of_subset (List.nodup_range (n := n)) h).perm_of_length_le hl.le
    rw [List.length_range] at hl
    have hb (x : Fin n) : p[x.val]'(hl ▸ x.isLt) < n :=
      List.mem_range.mp (hp.mem_iff.mpr (List.getElem_mem _))
    have hf : Function.Injective fun x : Fin n => (⟨p[x.val]'(hl ▸ x.isLt), hb x⟩ : Fin n) :=
      fun x y e => Fin.ext <| (hp.nodup_iff.mp List.nodup_range).getElem_inj_iff.mp
        (congrArg Fin.val e)
    exact ⟨.ofBijective _ (Finite.injective_iff_bijective.mp hf),
      List.ext_getElem (by simp [images, hl]) (by simp [images])⟩
  · rintro ⟨g, rfl⟩
    exact ⟨(images_perm g).length_eq, fun x hx => (images_perm g).mem_iff.mpr hx⟩

/-! ### Sifting permutations -/

private def raw {n : ℕ} (l : Level n) : RawLevel := (l.1, l.2.map images)

-- A sifting step divides by a representative with the right image of the base point, if any.
private theorem sift_cons {n : ℕ} (l : Level n) (L : List (Level n)) (g : Perm n) :
    (∃ t ∈ l.2, t l.1 = g l.1 ∧
      sift ((l :: L).map raw) (images g) = sift (L.map raw) (images (t⁻¹ * g))) ∨
    (∀ t ∈ l.2, t l.1 ≠ g l.1) ∧ sift ((l :: L).map raw) (images g) = [] := by
  have hs : sift ((l :: L).map raw) (images g) =
      sift (L.map raw) (((l.2.filter fun t => decide (t l.1 = g l.1)).map fun t =>
        images (t⁻¹ * g)).headD []) := by
    simp only [sift, List.map_cons, List.foldl_cons, step, raw, List.filter_map, List.map_map,
      Function.comp_def, images_getD, images_div, Fin.val_inj]
  rw [hs]
  cases h : l.2.filter fun t => decide (t l.1 = g l.1) with
  | nil =>
    refine .inr ⟨fun t ht e => ?_, ?_⟩
    · simpa [e] using List.filter_eq_nil_iff.mp h t ht
    · have hnil (l : RawLevel) : step [] l = [] := by
        unfold step
        cases l.2.filter fun t => decide (t.getD l.1 0 = ([] : Images).getD l.1 0) <;> simp
      simp only [List.map_nil, List.headD_nil, sift]
      clear hs
      induction L with
      | nil => rfl
      | cons m L ih => simpa [hnil] using ih
  | cons t T =>
    have ht := List.mem_filter.mp (h ▸ List.mem_cons_self : t ∈ l.2.filter _)
    exact .inl ⟨t, ht.1, of_decide_eq_true ht.2, rfl⟩

private def reps {n : ℕ} (L : List (Level n)) : List (Perm n) := L.flatMap fun l => l.2

private theorem mem_closure_of_sift {n : ℕ} (hn : 0 < n) (L : List (Level n)) {g : Perm n}
    (h : sift (L.map raw) (images g) = List.range n) : g ∈ Subgroup.closure {t | t ∈ reps L} := by
  induction L generalizing g with
  | nil => rw [images_eq_range.mp h]; exact one_mem _
  | cons l L ih =>
    rcases sift_cons l L g with ⟨t, ht, -, he⟩ | ⟨-, he⟩
    · have hm := mul_mem
        (Subgroup.subset_closure (k := {t | t ∈ reps (l :: L)}) (List.mem_append_left _ ht))
        (Subgroup.closure_mono (fun _ => List.mem_append_right _) (ih (he ▸ h)))
      rwa [mul_inv_cancel_left] at hm
    · exact absurd (congrArg List.length (he.symm.trans h)) (by simp; omega)

-- Schreier's argument, for `n > 0`. Suppose that at each level the identity is a representative and
-- the only one that fixes the base point, that later representatives fix earlier base points, and
-- that products of two representatives sift to the identity. Then an element of the group that the
-- representatives generate that fixes every base point is the identity.
private theorem eq_one_of_fixes {n : ℕ} (hn : 0 < n) (L : List (Level n))
    (h₁ : ∀ l ∈ L, 1 ∈ l.2 ∧ ∀ t ∈ l.2, t l.1 = l.1 → t = 1)
    (h₂ : L.Pairwise fun l m => ∀ t ∈ m.2, t l.1 = l.1)
    (h₃ : ∀ s ∈ reps L, ∀ t ∈ reps L,
      sift (L.map raw) (images (s * t)) = List.range n) {g : Perm n}
    (hg : g ∈ Subgroup.closure {t | t ∈ reps L}) (hf : ∀ l ∈ L, g l.1 = l.1) : g = 1 := by
  induction L generalizing g with
  | nil => simpa [reps] using hg
  | cons l L ih =>
    obtain ⟨h₂, h₂'⟩ := List.pairwise_cons.mp h₂
    obtain ⟨hl, h₁'⟩ := List.forall_mem_cons.mp h₁
    have hr {s} : s ∈ reps L → s ∈ reps (l :: L) := List.mem_append_right _
    have hfix {h : Perm n} (hh : h ∈ Subgroup.closure {t | t ∈ reps L}) : h l.1 = l.1 :=
      (Subgroup.closure_le (MulAction.stabilizer (Perm n) l.1)).mpr
        (fun s hs => have ⟨m, hm, hs⟩ := List.mem_flatMap.mp hs; h₂ m hm s hs) hh
    have hd (s) (hs : s ∈ reps (l :: L)) (t) (ht : t ∈ reps (l :: L)) :
        ∃ u ∈ l.2, u l.1 = (s * t) l.1 ∧
          sift (L.map raw) (images (u⁻¹ * (s * t))) = List.range n := by
      rcases sift_cons l L (s * t) with ⟨u, hu, hb, he⟩ | ⟨-, he⟩
      · exact ⟨u, hu, hb, he ▸ h₃ s hs t ht⟩
      · exact absurd (congrArg List.length (he.symm.trans (h₃ s hs t ht))) (by simp; omega)
    have hc : ∃ t ∈ l.2, t⁻¹ * g ∈ Subgroup.closure {t | t ∈ reps L} := by
      clear hf
      rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite] at hg
      induction hg using Submonoid.closure_induction_left with
      | one => exact ⟨1, hl.1, by simp⟩
      | mul_left s hs g _ ihg =>
        obtain ⟨t, ht, hm⟩ := ihg
        obtain ⟨u, hu, -, he⟩ := hd s hs t (List.mem_append_left _ ht)
        refine ⟨u, hu, ?_⟩
        have := mul_mem (mem_closure_of_sift hn L he) hm
        simpa [mul_assoc] using this
    obtain ⟨t, ht, hm⟩ := hc
    have ht' : t = 1 := hl.2 t ht <| by
      have := congrArg t (hfix hm)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel_left, hf l (.head _)] at this
      exact this.symm
    subst ht'
    refine ih h₁' h₂' (fun s hs t ht => ?_) (by simpa using hm) fun m hm => hf m (.tail _ hm)
    obtain ⟨u, hu, hb, he⟩ := hd s (hr hs) t (hr ht)
    have hu' : u = 1 := hl.2 u hu <| hb.trans <|
      hfix (mul_mem (Subgroup.subset_closure hs) (Subgroup.subset_closure ht))
    simpa [hu'] using he

private theorem okChain_iff {n : ℕ} {L : List (Level n)} :
    okChain (List.range n) (L.map raw) = true ↔
      (∀ l ∈ L, 1 ∈ l.2 ∧ ∀ t ∈ l.2, t l.1 = l.1 → t = 1) ∧
      (L.Pairwise fun l m => ∀ t ∈ m.2, t l.1 = l.1) ∧
      ∀ s ∈ reps L, ∀ t ∈ reps L,
        sift (L.map raw) (images (s * t)) = List.range n := by
  have hr : ((L.map raw).flatMap fun l => l.2) = (reps L).map images := by
    simp [reps, raw, List.flatMap_map, List.map_flatMap]
  have hp (g : Perm n) : isPerm (List.range n) (images g) = true := isPerm_iff.mpr ⟨g, rfl⟩
  have hl (l : Level n) : okLevel (List.range n) (raw l) = true ↔
      1 ∈ l.2 ∧ ∀ t ∈ l.2, t l.1 = l.1 → t = 1 := by
    simp [okLevel, raw, List.all_map, hp, images_eq_range, images_getD, Fin.val_inj,
      imp_iff_not_or, -List.getD_eq_getElem?_getD]
  simp only [okChain, hr, List.all_map, List.pairwise_map, Bool.and_eq_true, List.all_eq_true,
    Function.comp_apply, hl, images_mul, decide_eq_true_eq, and_assoc]
  simp [raw, images_getD, Fin.val_inj, -List.getD_eq_getElem?_getD]

/-! ### Representatives for a chain of point stabilizers -/

private theorem exists_transversal {n : ℕ} (H : Subgroup (Perm n)) (b : Fin n) :
    ∃ T : List (Perm n), T.length = n ∧ 1 ∈ T ∧ (∀ t ∈ T, t ∈ H ∧ (t b = b → t = 1)) ∧
      ∀ g ∈ H, ∃ t ∈ T, t b = g b := by
  have (y : Fin n) : ∃ t ∈ H, (t b = b → t = 1) ∧ ∀ g ∈ H, g b = y → t b = y := by
    by_cases hy : ∃ g ∈ H, g b = y ∧ y ≠ b
    · obtain ⟨g, hg, rfl, hb⟩ := hy
      exact ⟨g, hg, fun h => (hb h).elim, fun _ _ _ => rfl⟩
    · refine ⟨1, one_mem _, fun _ => rfl, fun g hg h => ?_⟩
      exact (not_not.mp fun hb => hy ⟨g, hg, h, Ne.symm hb⟩)
  choose f hf h₁ h₂ using this
  refine ⟨List.ofFn f, List.length_ofFn, List.mem_ofFn.mpr ⟨b, h₁ b (h₂ b 1 (one_mem _) rfl)⟩,
    ?_, fun g hg => ⟨_, List.mem_ofFn.mpr ⟨g b, rfl⟩, h₂ _ g hg rfl⟩⟩
  simpa [List.mem_ofFn] using fun y => ⟨hf y, h₁ y⟩

private theorem exists_levels {n : ℕ} (H : Subgroup (Perm n)) (B : List (Fin n))
    (hB : ∀ g ∈ H, (∀ b ∈ B, g b = b) → g = 1) :
    ∃ L : List (Level n), L.length = B.length ∧ (∀ l ∈ L, l.2.length = n) ∧
      (∀ t ∈ reps L, t ∈ H) ∧ (∀ l ∈ L, 1 ∈ l.2 ∧ ∀ t ∈ l.2, t l.1 = l.1 → t = 1) ∧
      (L.Pairwise fun l m => ∀ t ∈ m.2, t l.1 = l.1) ∧
      ∀ g ∈ H, sift (L.map raw) (images g) = List.range n := by
  induction B generalizing H with
  | nil =>
    refine ⟨[], rfl, by simp, by simp [reps], by simp, .nil, fun g hg => ?_⟩
    rw [hB g hg (by simp)]
    exact images_one n
  | cons b B ih =>
    obtain ⟨T, hT, h₁, hTH, hTb⟩ := exists_transversal H b
    obtain ⟨L, hl, hw, hH, h₂, h₃, hs⟩ := ih (H ⊓ MulAction.stabilizer (Perm n) b)
      fun g hg hf => hB g hg.1 (List.forall_mem_cons.mpr ⟨hg.2, hf⟩)
    refine ⟨(b, T) :: L, by simp [hl], List.forall_mem_cons.mpr ⟨hT, hw⟩, fun t ht => ?_,
      List.forall_mem_cons.mpr ⟨⟨h₁, fun t ht => (hTH t ht).2⟩, h₂⟩,
      .cons (fun m hm t ht => (hH t (List.mem_flatMap.mpr ⟨m, hm, ht⟩)).2) h₃, fun g hg => ?_⟩
    · exact (List.mem_append.mp ht).elim (fun h => (hTH t h).1) fun h => (hH t h).1
    · rcases sift_cons (b, T) L g with ⟨t, ht, he, h⟩ | ⟨h, -⟩
      · refine h.trans (hs _ ⟨H.mul_mem (H.inv_mem (hTH t ht).1) hg, ?_⟩)
        change t.symm (g b) = b
        rw [← he, Equiv.symm_apply_apply]
      · obtain ⟨t, ht, he⟩ := hTb g hg
        exact (h t ht he).elim

/-! ### Soundness and completeness -/

-- Levels that pass `okLevel` are the image lists of levels of permutations.
private theorem exists_levels_of_okLevel {n : ℕ} {c : List RawLevel}
    (h : ∀ l ∈ c, okLevel (List.range n) l = true) : ∃ L : List (Level n), L.map raw = c := by
  change c ∈ Set.range (List.map raw)
  rw [Set.range_list_map]
  intro l hl
  have h := h l hl
  simp only [okLevel, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  have hT : l.2 ∈ Set.range (List.map (images (n := n))) := by
    rw [Set.range_list_map]
    exact fun t ht => isPerm_iff.mp (h.2 t ht).1
  obtain ⟨T, hT⟩ := hT
  exact ⟨(⟨l.1, h.1.1⟩, T), Prod.ext rfl hT⟩

private theorem check_sound (i : PermutationGroupBaseInstance) (c : List RawLevel)
    (h : check (i, c) = true) : WellFormed i ∧ PermutationGroupBaseFeasible i := by
  obtain ⟨n, gs, K⟩ := i
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.all_eq_true] at h
  obtain ⟨hK, h⟩ := h
  cases gs with
  | nil => exact ⟨⟨by simp, hK⟩, ∅, by simp, by simp [group, generators]⟩
  | cons g₀ gs =>
    obtain ⟨⟨hc, hok⟩, hg⟩ := h.resolve_left (by simp)
    rw [List.headD_cons, (hg g₀ (by simp)).1.1] at hok hg
    have hn : 0 < n := hK.1.trans_le hK.2
    obtain ⟨L, rfl⟩ := exists_levels_of_okLevel (n := n) (c := c)
      (by simp only [okChain, Bool.and_eq_true, List.all_eq_true] at hok; exact hok.1.1)
    obtain ⟨h₁, h₂, h₃⟩ := okChain_iff.mp hok
    refine ⟨⟨fun p hp => ?_, hK⟩, (L.map Prod.fst).toFinset, ?_, le_antisymm ?_ bot_le⟩
    · obtain ⟨g, rfl⟩ := isPerm_iff.mp (hg p hp).1.2
      exact images_perm g
    · exact (List.toFinset_card_le _).trans (by simpa using hc)
    · intro g ⟨hgr, hfix⟩
      refine Subgroup.mem_bot.mpr (eq_one_of_fixes hn L h₁ h₂ h₃ ?_ fun l hl => ?_)
      · refine (Subgroup.closure_le _).mpr ?_ hgr
        rintro t ⟨p, hp, ht⟩
        obtain ⟨⟨-, hpm⟩, hps⟩ := hg p hp
        obtain ⟨u, rfl⟩ := isPerm_iff.mp hpm
        obtain rfl : t = u := Equiv.ext fun x => Fin.ext ((ht x).trans (images_getD u x))
        exact mem_closure_of_sift hn L hps
      · exact (mem_fixingSubgroup_iff _).mp hfix l.1 (by simpa using ⟨l.2, hl⟩)

private theorem length_encode_levels {n m : ℕ} (hn : n ≤ m) (L : List (Level n))
    (hL : L.length ≤ n) (hw : ∀ l ∈ L, l.2.length = n) :
    (bitEncode (L.map raw)).length ≤
      m * (2 * (2 * m + 1 + m * (2 * (m * (2 * m + 1)) + 1)) + 1) := by
  have hv (x : Fin n) : (bitEncode x.val).length ≤ m := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (x.isLt.le.trans hn)
  refine (PolyRaw.length_encode_list_le _ (2 * m + 1 + m * (2 * (m * (2 * m + 1)) + 1)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using hL.trans hn))
  simp only [List.forall_mem_map]
  intro l hl
  rw [PolyRaw.length_encode_prod]
  refine Nat.add_le_add (by simpa [raw] using hv l.1) ?_
  refine (PolyRaw.length_encode_list_le _ (m * (2 * m + 1)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [raw, hw l hl] using hn))
  simp only [raw, List.forall_mem_map]
  intro g _
  refine (PolyRaw.length_encode_list_le _ m ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [images] using hn))
  simpa [images, List.mem_ofFn] using fun x => hv (g x)

private theorem exists_check (i : PermutationGroupBaseInstance)
    (h : WellFormed i ∧ PermutationGroupBaseFeasible i) :
    ∃ c : List RawLevel, check (i, c) = true ∧
      (bitEncode c).length ≤ (.X * (2 * (2 * .X + 1 + .X * (2 * (.X * (2 * .X + 1)) + 1)) + 1) :
        Polynomial ℕ).eval (bitEncode i).length := by
  classical
  obtain ⟨n, gs, K⟩ := i
  obtain ⟨⟨hp, hK⟩, B, hB, hbot⟩ := h
  cases gs with
  | nil => exact ⟨[], by simpa [check] using hK, by simp [PolyRaw.encode_nil]⟩
  | cons g₀ gs =>
    obtain ⟨L, hl, hw, hH, h₁, h₂, hs⟩ := exists_levels (group (n, g₀ :: gs, K)) B.toList
      fun g hg hf => by
        rw [← Subgroup.mem_bot, ← hbot]
        exact ⟨hg, (mem_fixingSubgroup_iff _).mpr fun b hb => hf b (by simpa using hb)⟩
    rw [Finset.length_toList] at hl
    have h₀ : g₀.length = n := by simpa using (hp g₀ (by simp)).length_eq
    refine ⟨L.map raw, ?_, ?_⟩
    · simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.headD_cons, h₀, List.length_map]
      refine ⟨hK, .inr ⟨⟨hl.le.trans hB, okChain_iff.mpr ⟨h₁, h₂, fun s hs' t ht =>
        hs _ (mul_mem (hH s hs') (hH t ht))⟩⟩, fun p hpm => ?_⟩⟩
      have hr := hp p hpm
      have hl : p.length = (List.range n).length := hr.length_eq
      have hi : isPerm (List.range n) p = true := by
        simpa [isPerm, hl] using fun x hx => hr.mem_iff.mpr (List.mem_range.mpr hx)
      obtain ⟨g, rfl⟩ := isPerm_iff.mp hi
      exact ⟨⟨by simpa using hl, hi⟩, hs g (Subgroup.subset_closure
        ⟨_, hpm, fun x => (images_getD g x).symm⟩)⟩
    · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      refine length_encode_levels ?_ L (hl.le.trans (hB.trans hK.2)) hw
      calc n = g₀.length := h₀.symm
        _ ≤ (bitEncode g₀).length := PolyRaw.length_le_encode_list _
        _ ≤ (bitEncode (g₀ :: gs)).length := PolyRaw.length_encode_mem_le (by simp)
        _ ≤ _ := (PolyRaw.length_encode_fst_le (g₀ :: gs, K)).trans
          (PolyRaw.length_encode_snd_le (n, g₀ :: gs, K))

/-- **PERMUTATION GROUP BASE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem permutationGroupBase_mem_NP :
    permutationGroupBaseDec ∈ Cslib.Complexity.NP
    := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hc)
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hd)
      polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat (polyCanonical_list hc)))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_list hd)))
    (fun x => ?_) polyRaw_check check_sound _ exists_check
  unfold permutationGroupBaseDec
  cases bitDecode (α := PermutationGroupBaseInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.PermutationGroupBase

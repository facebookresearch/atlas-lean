/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Perm.Cycle.Transposition
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.Group

/-!
# Replacing one letter in a cycle

A marked cycle is recorded as a list, even for a fixed point. A second permutation
on a disjoint alphabet supplies the word to insert and at most one other
nontrivial cycle.
Two swaps isolate the old mark. After deleting it, the new mark can belong to
either the expanded cycle or the other cycle.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SparseCycleProduct

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The marked length and a multiset of additional lengths, including ones. -/
abbrev Profile := ℕ × Multiset ℕ

/-- The permutation factors as the cycle of a nonrepeating word of length `X.1`
containing `p` and a permutation fixing that word. The latter has cycle type
obtained by keeping the entries of `X.2` at least two. This condition alone
places no requirement on how many ones occur in `X.2`. -/
def Marked [Fintype α] (f : Equiv.Perm α) (p : α) (X : Profile) : Prop :=
  ∃ (l : List α) (r : Equiv.Perm α), l.Nodup ∧ p ∈ l ∧ l.length = X.1 ∧
    f = l.formPerm * r ∧ (∀ x ∈ l, r x = x) ∧ r.cycleType = X.2.filter (2 ≤ ·)

/-- Grow the marked cycle, set aside a separate cycle of length `s`, or finish
the marked cycle after growing it by `b` and transfer the mark. -/
inductive Step
  | grow
  | loose (s : ℕ)
  | turn (b : ℕ)

/-- Update a profile using the step parameter `m`. Growth adds `m` to the marked length,
a loose step adds `m - s` and records `s`, and a turn adds `b` to the old length
and records it, making `m - b` the new marked length. Subtraction is in ℕ. -/
def Step.act (m : ℕ) (X : Profile) : Step → Profile
  | grow => (X.1 + m, X.2)
  | loose s => (X.1 + (m - s), s ::ₘ X.2)
  | turn b => (m - b, (X.1 + b) ::ₘ X.2)

/-- Conditions on the tail `ys` of the inserted word starting at `u`, the
other word `zs`, and the output mark `o` for a given step. -/
def Step.fits (m : ℕ) (u o : α) (ys zs : List α) : Step → Prop
  | grow => ys.length = m ∧ zs = [] ∧ o ∈ u :: ys
  | loose s => ys.length = m - s ∧ zs.length = s ∧ o ∈ u :: ys
  | turn b => ys.length = b ∧ zs.length = m - b ∧ o ∈ zs

/-- The permutation is the product of the cycles of two disjoint nonrepeating
words satisfying `Step.fits` for `m` and `d`, starting the first at `u` and
marking `o` for output. The second word may be empty. -/
def Piece (g : Equiv.Perm α) (u o : α) (m : ℕ) (d : Step) : Prop :=
  ∃ ys zs : List α, ((u :: ys) ++ zs).Nodup ∧
    g = (u :: ys).formPerm * zs.formPerm ∧ d.fits m u o ys zs

private theorem apart {r : Equiv.Perm α} {l : List α} (h : ∀ x ∈ l, r x = x) :
    Equiv.Perm.Disjoint l.formPerm r := by
  intro x
  by_cases hx : x ∈ l
  · exact .inr (h x hx)
  · exact .inl (List.formPerm_apply_of_notMem hx)

private theorem word_type [Fintype α] {l : List α} (hl : l.Nodup) :
    l.formPerm.cycleType = if 2 ≤ l.length then {l.length} else 0 := by
  split
  next h =>
    rw [(List.isCycle_formPerm hl h).cycleType, l.support_formPerm_of_nodup hl,
      List.toFinset_card_of_nodup hl]
    rintro x rfl
    simp at h
  next h =>
    match l with
    | [] | [_] => simp
    | _ :: _ :: _ => simp at h

/-- The nontrivial cycle lengths of a marked permutation are obtained by
discarding entries below two from the combined profile. -/
theorem Marked.type [Fintype α] {f : Equiv.Perm α} {p : α} {X : Profile}
    (h : Marked f p X) :
    f.cycleType = (X.1 ::ₘ X.2).filter (2 ≤ ·) := by
  obtain ⟨l, r, hl, _, he, rfl, hf, hr⟩ := h
  rw [(apart hf).cycleType_mul, word_type hl, he, hr, Multiset.filter_cons]

/-- Inversion reverses a marked word without changing its lengths or its mark. -/
theorem Marked.inv [Fintype α] {f : Equiv.Perm α} {p : α} {X : Profile}
    (h : Marked f p X) : Marked f⁻¹ p X := by
  obtain ⟨l, r, hl, hp, he, rfl, hf, hr⟩ := h
  refine ⟨l.reverse, r⁻¹, by simpa, by simpa, by simpa, ?_, ?_, by rwa [r.cycleType_inv]⟩
  · rw [(apart hf).commute.eq, mul_inv_rev, List.formPerm_reverse]
  · intro x hx
    exact r.injective (by simp [hf x (List.mem_reverse.mp hx)])

private theorem rooted [Fintype α] {f : Equiv.Perm α} {p : α} {X : Profile}
    (h : Marked f p X) :
    ∃ (xs : List α) (r : Equiv.Perm α), (p :: xs).Nodup ∧ xs.length + 1 = X.1 ∧
      f = (p :: xs).formPerm * r ∧ (∀ x ∈ p :: xs, r x = x) ∧
      r.cycleType = X.2.filter (2 ≤ ·) := by
  obtain ⟨l, r, hl, hp, he, rfl, hf, hr⟩ := h
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hp
  have rot : a ++ p :: b ~r (p :: b) ++ a := List.isRotated_append
  exact ⟨b ++ a, r, rot.nodup_iff.mp hl, rot.perm.length_eq.symm.trans he,
    congrArg (· * r) (List.formPerm_eq_of_isRotated hl rot),
    fun x hx => hf x (rot.perm.mem_iff.mpr hx), hr⟩

private theorem word_map (i : α → β) (hi : Function.Injective i) (l : List α) (x : α) :
    (l.map i).formPerm (i x) = i (l.formPerm x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [List.map_cons, List.formPerm_cons_cons, Equiv.Perm.mul_apply] at ih ⊢
      rw [ih]
      simp [Equiv.swap_apply_def, hi.eq_iff, apply_ite i]

private theorem inl_word (l : List α) :
    Equiv.Perm.sumCongr l.formPerm (1 : Equiv.Perm β) =
      (l.map Sum.inl).formPerm := by
  ext x
  cases x with
  | inl x => exact (word_map Sum.inl Sum.inl_injective l x).symm
  | inr y => exact (List.formPerm_apply_of_notMem (by simp)).symm

private theorem inr_word (l : List β) :
    Equiv.Perm.sumCongr (1 : Equiv.Perm α) l.formPerm =
      (l.map Sum.inr).formPerm := by
  ext x
  cases x with
  | inl x => exact (List.formPerm_apply_of_notMem (by simp)).symm
  | inr y => exact (word_map Sum.inr Sum.inr_injective l y).symm

private theorem inl_type [Fintype α] [Fintype β] (f : Equiv.Perm α) :
    (f.sumCongr (1 : Equiv.Perm β)).cycleType = f.cycleType := by
  classical
  let i : α ↪ α ⊕ β := Function.Embedding.inl
  have he : f.sumCongr (1 : Equiv.Perm β) = f.viaEmbedding i := by
    ext x
    cases x with
    | inl x => exact (f.viaEmbedding_apply i x).symm
    | inr y =>
      apply (f.viaEmbedding_apply_of_notMem i _ _).symm
      rintro ⟨x, hx⟩
      cases hx
  rw [he]
  exact @Equiv.Perm.cycleType_extendDomain α _ _ _ _ _ _ (fun _ => Classical.propDecidable _)
    (Equiv.ofInjective i.toFun i.injective) f


-- Commuting the right swap past the permutation leaves these two swaps.
-- If the old word is a singleton they cancel. Otherwise use
-- Equiv.Perm.CycleSplice.formPerm_append_heads on its tail.
private theorem insert_word (p u : α) (xs ys : List α)
    (h : ((p :: xs) ++ (u :: ys)).Nodup) :
    Equiv.swap p u * Equiv.swap ((p :: xs).formPerm p) u *
      ((p :: xs).formPerm * (u :: ys).formPerm) =
      (xs ++ (u :: ys)).formPerm := by
  cases xs with
  | nil => simp
  | cons x xs =>
    have hp : p ≠ x := fun he => h.notMem (by simp [he])
    have hpu : p ≠ u := fun he => h.notMem (by simp [he])
    rw [List.formPerm_apply_head _ _ _ h.of_append_left,
      Equiv.Perm.CycleSplice.formPerm_append_heads _ _ _ _ h.of_cons,
      List.formPerm_cons_cons p, ← mul_assoc, mul_assoc (Equiv.swap p u),
      ← mul_assoc (Equiv.swap x u), Equiv.mul_swap_eq_swap_mul (Equiv.swap x u) p x,
      Equiv.swap_apply_of_ne_of_ne hp hpu, Equiv.swap_apply_left,
      ← mul_assoc, Equiv.swap_mul_self_mul, mul_assoc]

/-- Swap the two ports around the disjoint sum, with `g v` as the start
of the inserted word. -/
def paste (p : α) (v : β) (f : Equiv.Perm α) (g : Equiv.Perm β) : Equiv.Perm (α ⊕ β) :=
  Equiv.swap (.inl p) (.inr (g v)) * f.sumCongr g * Equiv.swap (.inl p) (.inr v)

/-- The swaps make the old mark a fixed point. -/
theorem paste_fixed (p : α) (v : β) (f : Equiv.Perm α) (g : Equiv.Perm β) :
    paste p v f g (.inl p) = .inl p := by
  simp [paste]

/-- The predecessor of a nonfixed mark now leads to the start of the inserted word. -/
theorem paste_incoming {p x : α} (v : β) {f : Equiv.Perm α} (g : Equiv.Perm β)
    (hx : x ≠ p) (h : f x = p) : paste p v f g (.inl x) = .inr (g v) := by
  simp [paste, Equiv.swap_apply_def, hx, h]

/-- The last letter leads to the old successor for a nonfixed mark, and
back to the start of the inserted word for a fixed mark. -/
theorem paste_outgoing (p : α) (v : β) (f : Equiv.Perm α) (g : Equiv.Perm β) :
    paste p v f g (.inr v) = if f p = p then .inr (g v) else .inl (f p) := by
  simp [paste, Equiv.swap_apply_def]

omit [DecidableEq α] [DecidableEq β] in
private theorem mixed {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.map (Sum.inl : α → α ⊕ β) ++ ys.map Sum.inr).Nodup := by
  rw [List.nodup_append]
  refine ⟨hx.map Sum.inl_injective, hy.map Sum.inr_injective, ?_⟩
  simp

private theorem paste_eq (p : α) (u v : β) (xs : List α) (ys zs : List β)
    (r : Equiv.Perm α) (f : Equiv.Perm α) (g : Equiv.Perm β)
    (hx : (p :: xs).Nodup) (hy : (u :: ys).Nodup)
    (hf : f = (p :: xs).formPerm * r) (hr : r p = p)
    (hg : g = (u :: ys).formPerm * zs.formPerm) (hu : g v = u) :
    paste p v f g =
      (xs.map Sum.inl ++ (u :: ys).map Sum.inr).formPerm *
        ((zs.map Sum.inr).formPerm * r.sumCongr 1) := by
  have eq : f.sumCongr g =
      ((Sum.inl p :: xs.map Sum.inl).formPerm *
        (Sum.inr u :: ys.map Sum.inr).formPerm) *
        ((zs.map Sum.inr).formPerm * r.sumCongr 1) := by
    rw [← List.map_cons, ← List.map_cons, ← inl_word, ← inr_word, ← inr_word]
    simp only [Equiv.Perm.sumCongr_mul, one_mul, mul_one, hf, hg]
  unfold paste
  rw [mul_assoc, Equiv.mul_swap_eq_swap_mul, Equiv.Perm.sumCongr_apply,
    Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr, hu, eq,
    show f p = (p :: xs).formPerm p by rw [hf, Equiv.Perm.mul_apply, hr],
    ← word_map (Sum.inl : α → α ⊕ β) Sum.inl_injective, List.map_cons,
    ← mul_assoc, ← mul_assoc, insert_word _ _ _ _ (mixed hx hy), List.map_cons]


omit [DecidableEq α] in
/-- A permutation fixing `p` preserves its complement in both directions by
`Function.Injective.ne_iff`. -/
theorem off {f : Equiv.Perm α} {p : α} (h : f p = p) (x : α) :
    f x ≠ p ↔ x ≠ p := by
  conv_lhs => rhs; rw [← h]
  exact f.injective.ne_iff

/-- The alphabet after deleting the old mark from the disjoint sum. -/
abbrev Next (p : α) (β : Type) := {x : α ⊕ β // x ≠ Sum.inl p}

/-- The copy of a new letter in the alphabet with the old mark deleted. -/
def fresh (p : α) (o : β) : Next p β := ⟨.inr o, by simp⟩

/-- Insert the cycle through `g v` in place of `p`, then remove `p`. -/
def splice (p : α) (v : β) (f : Equiv.Perm α) (g : Equiv.Perm β) :
    Equiv.Perm (Next p β) :=
  (paste p v f g).subtypePerm (off (paste_fixed p v f g))

private theorem restrict_word [Fintype α] {f r : Equiv.Perm α} {p : α}
    (hp : f p = p) (o : {x : α // x ≠ p}) {l : List α} {X : Profile}
    (hl : l.Nodup) (ho : o.val ∈ l) (hn : p ∉ l) (ha : l.length = X.1)
    (he : f = l.formPerm * r) (hf : ∀ x ∈ l, r x = x)
    (ht : r.cycleType = X.2.filter (2 ≤ ·)) :
    Marked (f.subtypePerm (off hp)) o X := by
  have hr : r p = p := by
    apply l.formPerm.injective
    rw [List.formPerm_apply_of_notMem hn]
    exact (congrArg (fun g : Equiv.Perm α => g p) he.symm).trans hp
  have hm : ∀ x ∈ l, x ≠ p := fun x hx h => hn (h ▸ hx)
  let w := l.attachWith (· ≠ p) hm
  have hw : w.map Subtype.val = l := List.attachWith_map_subtype_val hm
  refine ⟨w, r.subtypePerm (off hr), List.nodup_attachWith.mpr hl,
    (List.mem_attachWith hm o).mpr ho, by simpa [w], ?_, ?_, ?_⟩
  · ext x
    change f x.val = (w.formPerm (r.subtypePerm (off hr) x)).val
    rw [← word_map Subtype.val Subtype.val_injective, hw, he]
    rfl
  · intro x hx
    exact Subtype.ext (hf x.val (hw ▸ List.mem_map_of_mem hx))
  · rw [← Equiv.Perm.cycleType_ofSubtype, Equiv.Perm.ofSubtype_subtypePerm _ (by
      rintro x hx rfl
      exact hx hr), ht]

private theorem restrict_two [Fintype α] {f r : Equiv.Perm α} {p : α}
    (hp : f p = p) (o : {x : α // x ≠ p}) {l k : List α} {X : Profile}
    (hl : (l ++ k).Nodup) (ho : o.val ∈ l) (hn : p ∉ l) (ha : l.length = X.1)
    (he : f = l.formPerm * (k.formPerm * r)) (hf : ∀ x ∈ l ++ k, r x = x)
    (ht : (if 2 ≤ k.length then {k.length} else 0) + r.cycleType = X.2.filter (2 ≤ ·)) :
    Marked (f.subtypePerm (off hp)) o X := by
  refine restrict_word hp o hl.of_append_left ho hn ha he ?_ ?_
  · intro x hx
    rw [Equiv.Perm.mul_apply, hf x (List.mem_append_left _ hx),
      List.formPerm_apply_of_notMem (fun h => hl.disjoint hx h)]
  · rw [(apart (l := k) (fun x hx => hf x (List.mem_append_right _ hx))).cycleType_mul,
      word_type hl.of_append_right, ht]

/-- For finite alphabets, splicing a piece with incoming letter `g v` into a marked
permutation and marking the specified output realizes the profile update for
that piece, including when either incoming cycle is a singleton. -/
theorem Marked.splice [Fintype α] [Fintype β] {f : Equiv.Perm α} {g : Equiv.Perm β}
    {p : α} {o v : β} {m : ℕ} {d : Step} {X : Profile}
    (h : Marked f p X) (t : Piece g (g v) o m d) :
    Marked (splice p v f g) (fresh p o) (d.act m X) := by
  obtain ⟨xs, r, hx, ha, he, hf, ht⟩ := rooted h
  obtain ⟨ys, zs, hy, hg, hd⟩ := t
  let l := xs.map (Sum.inl : α → α ⊕ β) ++ (g v :: ys).map Sum.inr
  let k := zs.map (Sum.inr : β → α ⊕ β)
  let R := r.sumCongr (1 : Equiv.Perm β)
  have hn : (l ++ k).Nodup := by
    dsimp [l, k]
    rw [List.append_assoc, ← List.map_append]
    exact mixed hx.of_cons hy
  have hp : Sum.inl p ∉ l := by simp [l, hx.notMem]
  have hk : Sum.inl p ∉ k := by simp [k]
  have hR : ∀ x ∈ l ++ k, R x = x := by
    rintro (a | b) hm
    · have ha' : a ∈ xs := by simpa [l, k] using hm
      exact congrArg Sum.inl (hf a (List.mem_cons_of_mem _ ha'))
    · rfl
  have hL : l.length = X.1 + ys.length := by simp [l]; omega
  have hK : k.length = zs.length := List.length_map _
  have hT : R.cycleType = X.2.filter (2 ≤ ·) := (inl_type r).trans ht
  have eq : paste p v f g = l.formPerm * (k.formPerm * R) :=
    paste_eq p (g v) v xs ys zs r f g hx hy.of_append_left he (hf p List.mem_cons_self) hg rfl
  have hold : o ∈ g v :: ys → (fresh p o).val ∈ l :=
    fun ho => List.mem_append_right _ (List.mem_map_of_mem ho)
  cases d with
  | grow =>
    obtain ⟨hy', hz, ho⟩ := hd
    exact restrict_two (paste_fixed ..) _ hn (hold ho) hp (hL.trans (by rw [hy']; rfl))
      eq hR (by simp [hK, hz, hT, Step.act])
  | loose s =>
    obtain ⟨hy', hz, ho⟩ := hd
    exact restrict_two (paste_fixed ..) _ hn (hold ho) hp (hL.trans (by rw [hy']; rfl))
      eq hR (by rw [hK, hz, hT]; exact (Multiset.filter_cons X.2).symm)
  | turn b =>
    obtain ⟨hy', hz, ho⟩ := hd
    have hc : Equiv.Perm.Disjoint l.formPerm k.formPerm :=
      apart (fun x h => List.formPerm_apply_of_notMem (fun h' => hn.disjoint h h'))
    rw [← mul_assoc, hc.commute.eq, mul_assoc] at eq
    refine restrict_two (paste_fixed ..) _ (List.nodup_append_comm.mp hn)
      (List.mem_map_of_mem ho) hk (hK.trans hz) eq ?_ ?_
    · intro x hx'
      exact hR x (by simpa [List.mem_append, or_comm] using hx')
    · rw [hL, hy', hT]
      exact (Multiset.filter_cons X.2).symm

end MathlibExt.GroupTheory.SparseCycleProduct

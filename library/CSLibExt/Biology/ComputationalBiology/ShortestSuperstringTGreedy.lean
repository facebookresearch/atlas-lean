/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Biology.ComputationalBiology.ShortestSuperstringGreedyDefs
import CSLibExt.Biology.ComputationalBiology.ShortestSuperstringMGreedy

/-!
# TGREEDY is a 3-approximation

For a substring-free input without repetitions, every result of applying GREEDY to the strings
finished by MGREEDY is a common superstring of the input. Its length is at most three times the
optimum, regardless of how either run breaks ties.

## References

* [A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, *Linear approximation of shortest
  superstrings* (Section 2, Lemma 7; Section 3, Theorem 10; Section 4, Theorem 11)][blum1994linear]
-/

set_option autoImplicit false

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted

/-! ### Overlaps, orderings and weights -/

/-- Extending the second string never lowers an overlap. -/
private theorem overlap_le_append_right {α : Type*} [DecidableEq α] (z x e : List α) :
    overlap z x ≤ overlap z (x ++ e) := by
  rcases eq_or_ne z [] with rfl | hz
  · simp [overlap_nil_left]
  rcases eq_or_ne x [] with rfl | hx
  · simp [overlap_nil_right]
  obtain ⟨a, v, b, ha, hb, hza, hxv, hv⟩ := overlap_decomp hz hx
  rw [← hv, hza, hxv, List.append_assoc]
  exact le_overlap_append ha (by simp [hb])

/-- Extending the first string to the left never lowers an overlap. -/
private theorem overlap_le_append_left {α : Type*} [DecidableEq α] (e y w : List α) :
    overlap y w ≤ overlap (e ++ y) w := by
  rcases eq_or_ne y [] with rfl | hy
  · simp [overlap_nil_left]
  rcases eq_or_ne w [] with rfl | hw
  · simp [overlap_nil_right]
  obtain ⟨a, v, b, ha, hb, hya, hwv, hv⟩ := overlap_decomp hy hw
  rw [← hv, hya, hwv, ← List.append_assoc]
  exact le_overlap_append (by simp [ha]) hb

/-- Two entries of a list at distinct positions. -/
private theorem exists_pos_of_perm {α : Type*} {L : List (List α)} {u v : List α}
    {R : List (List α)} (h : L.Perm (u :: v :: R)) :
    ∃ i j : Fin L.length, i ≠ j ∧ L.get i = u ∧ L.get j = v := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (h.symm.subset List.mem_cons_self)
  have h2 : (L.eraseIdx i).Perm (v :: R) := by
    have h3 : (L.get i :: L.eraseIdx i).Perm (u :: v :: R) :=
      (List.getElem_cons_eraseIdx_perm i.isLt).trans h
    rw [hi] at h3
    exact h3.cons_inv
  obtain ⟨j, hj, hji, hjv⟩ :=
    List.mem_eraseIdx_iff_getElem.mp (h2.symm.subset List.mem_cons_self)
  exact ⟨i, ⟨j, hj⟩, fun e => hji (congrArg Fin.val e).symm, hi, hjv⟩

private theorem wt_perm {α : Type*} [DecidableEq α] {L L' : List (List α)} (h : L.Perm L') :
    wt L = wt L' :=
  (h.map _).sum_eq

/-! ### Total overlap along a path -/

private theorem pathOv_nil {α : Type*} [DecidableEq α] : pathOv ([] : List (List α)) = 0 := rfl

private theorem pathOv_singleton {α : Type*} [DecidableEq α] (a : List α) : pathOv [a] = 0 :=
  rfl

/-- Putting `a` before the path `l` adds the overlap of `a` with the first string of `l`. An empty
`l` counts as starting with the empty string, which overlaps nothing. -/
private theorem pathOv_cons {α : Type*} [DecidableEq α] (a : List α) (l : List (List α)) :
    pathOv (a :: l) = overlap a (l.headD []) + pathOv l := by
  cases l with
  | nil => simp [pathOv_singleton, pathOv_nil, overlap_nil_right]
  | cons b l => rfl

/-- Joining the paths `l₁` and `l₂` adds the overlap of the last string of `l₁` with the first
string of `l₂`, which is `0` when either path is empty. -/
private theorem pathOv_append {α : Type*} [DecidableEq α] (l₂ : List (List α)) :
    ∀ l₁ : List (List α), pathOv (l₁ ++ l₂) =
      pathOv l₁ + overlap (l₁.getLastD []) (l₂.headD []) + pathOv l₂
  | [] => by simp [pathOv_nil, overlap_nil_left]
  | [a] => by simp [pathOv_cons, pathOv_nil, overlap_nil_right]
  | a :: b :: l₁ => by
    have := pathOv_append l₂ (b :: l₁)
    simp only [List.cons_append, pathOv_cons, List.headD_cons, List.getLastD_cons] at this ⊢
    omega

/-! ### GREEDY keeps at least half of the overlap of every ordering -/

/-- **Exchange step**: an ordering of `x :: y :: rest` whose consecutive overlaps are at most
`ov(x, y)` turns into an ordering of `mergeStr x y :: rest` losing at most `2 ov(x, y)`. -/
private theorem path_exchange {α : Type*} [DecidableEq α] {x y : List α}
    {rest π : List (List α)} (hπ : π.Perm (x :: y :: rest))
    (hmax : ∀ P u v Q, π = P ++ u :: v :: Q → overlap u v ≤ overlap x y) :
    ∃ π' : List (List α), π'.Perm (mergeStr x y :: rest) ∧
      pathOv π ≤ pathOv π' + 2 * overlap x y := by
  have hzm : ∀ z, overlap z x ≤ overlap z (mergeStr x y) := fun z => by
    rw [mergeStr_eq]
    exact overlap_le_append_right z x _
  have hmw : ∀ w, overlap y w ≤ overlap (mergeStr x y) w := fun w =>
    overlap_le_append_left _ y w
  -- Every junction of `π` has overlap at most `ov(x, y)`.
  have hcut : ∀ P l r, π = P ++ l ++ r →
      overlap (l.getLastD []) (r.headD []) ≤ overlap x y := by
    intro P l r e
    rcases List.eq_nil_or_concat l with rfl | ⟨l, u, rfl⟩
    · simp [overlap_nil_left]
    cases r with
    | nil => simp [overlap_nil_right]
    | cons v r => simpa using hmax (P ++ l) u v r (by simp [e])
  obtain ⟨A, D, rfl⟩ := List.append_of_mem (hπ.symm.subset List.mem_cons_self)
  have hAD : (A ++ D).Perm (y :: rest) := (List.perm_middle.symm.trans hπ).cons_inv
  rcases List.mem_append.mp (hAD.symm.subset List.mem_cons_self) with hy | hy
  · -- `y` comes before `x`
    obtain ⟨A', B, rfl⟩ := List.append_of_mem hy
    have hr : (A' ++ (B ++ D)).Perm rest := by
      have h := hAD
      rw [List.append_assoc, List.cons_append] at h
      exact (List.perm_middle.symm.trans h).cons_inv
    refine ⟨A' ++ D ++ (B ++ [mergeStr x y]), ?_, ?_⟩
    · have h1 : A' ++ D ++ (B ++ [mergeStr x y]) = A' ++ (D ++ B) ++ [mergeStr x y] := by simp
      rw [h1]
      exact (List.perm_append_singleton _ _).trans
        (((List.perm_append_comm.append_left A').trans hr).cons _)
    · have h1 := hcut [] A' (y :: B ++ x :: D) (by simp)
      have h2 := hcut A' [y] (B ++ x :: D) (by simp)
      have h3 := hcut (A' ++ y :: B) [x] D (by simp)
      have h4 := monge x y (A'.getLastD []) (D.headD []) h3 h1
      have h5 := hzm (B.getLastD [])
      simp only [List.append_assoc A' (y :: B), List.cons_append, pathOv_append, pathOv_cons,
        List.headD_cons, List.getLastD_cons, List.getLastD_nil] at h2 ⊢
      omega
  · -- `x` comes before `y`
    obtain ⟨B, C, rfl⟩ := List.append_of_mem hy
    have hr : (A ++ (B ++ C)).Perm rest := by
      have h : (A ++ B ++ y :: C).Perm (y :: rest) := by
        rw [List.append_assoc]
        exact hAD
      rw [← List.append_assoc]
      exact (List.perm_middle.symm.trans h).cons_inv
    refine ⟨A ++ mergeStr x y :: C ++ B, ?_, ?_⟩
    · rw [List.append_assoc]
      exact List.perm_middle.trans (((List.perm_append_comm.append_left A).trans hr).cons _)
    · have h1 := hcut A [x] (B ++ y :: C) (by simp)
      have h2 := hcut (A ++ [x]) B (y :: C) (by simp)
      have h3 := hzm (A.getLastD [])
      have h4 := hmw (C.headD [])
      simp only [pathOv_append, pathOv_cons, List.headD_cons, List.getLastD_cons,
        List.getLastD_nil] at h1 h2 ⊢
      omega

/-- **GREEDY keeps at least half of the overlap of every ordering** `π` of its input `L`:
`2 |r| + pathOv π ≤ 2 Σ_{s ∈ L} |s|`. The proof of the source's Theorem 11 uses the corresponding
fact about compression, from Tarhio and Ukkonen and from Turner; here it is proved directly. -/
private theorem greedy_half {α : Type*} [DecidableEq α] {L : List (List α)} {r : List α}
    (h : GreedyReaches L r) :
    ∀ π : List (List α), π.Perm L → 2 * r.length + pathOv π ≤ 2 * tlen L := by
  induction h with
  | single s =>
    intro π hπ
    rw [List.perm_singleton.mp hπ, pathOv_singleton, tlen_cons]
    simp [tlen]
  | step L i j hij hmax r h ih =>
    intro π hπ
    have hp := perm_eraseTwo L hij
    have hsplit : ∀ P u v Q, π = P ++ u :: v :: Q →
        overlap u v ≤ overlap (L.get i) (L.get j) := by
      intro P u v Q e
      have h1 : L.Perm (u :: v :: (P ++ Q)) := by
        rw [e] at hπ
        exact hπ.symm.trans (List.perm_middle.trans (List.perm_middle.cons u))
      obtain ⟨i', j', hne, hi', hj'⟩ := exists_pos_of_perm h1
      rw [← hi', ← hj']
      exact hmax i' j' hne
    obtain ⟨π', hπ', hle⟩ := path_exchange (hπ.trans hp) hsplit
    have h2 := ih π' hπ'
    have hlen := length_mergeStr (L.get i) (L.get j)
    rw [tlen_cons] at h2
    rw [tlen_perm hp, tlen_cons, tlen_cons]
    omega

/-! ### A finished string does not occur in a later merge -/

/-- **A finished string does not occur in a later merge.** If `t` lies in neither `x` nor `y`,
contains neither of them, and `ov(x, t)` and `ov(t, y)` are at most `ov(t, t)`, then `t` does not
occur in the merge of `x` and `y`: by the Monge property, an occurrence across the junction would
force the proper self-overlap `ov(t, t)` to be at least `|t|`. -/
private theorem not_infix_mergeStr {α : Type*} [DecidableEq α] {t x y : List α}
    (htx : ¬ t <:+: x) (hty : ¬ t <:+: y) (hxt : ¬ x <:+: t) (hyt : ¬ y <:+: t)
    (hxo : overlap x t ≤ overlap t t) (hyo : overlap t y ≤ overlap t t) :
    ¬ t <:+: mergeStr x y := by
  rintro ⟨P, Q, hPQ⟩
  have e1 : P ++ (t ++ Q) = x.take (x.length - overlap x y) ++ y := by
    rw [← List.append_assoc, hPQ]
    rfl
  have e2 : P ++ (t ++ Q) = x ++ y.drop (overlap x y) := by
    rw [← List.append_assoc, hPQ, mergeStr_eq]
  have hdo := drop_overlap x y
  have hoxl := overlap_le_left x y
  generalize ho : overlap x y = o at e1 e2 hdo hoxl
  rcases List.append_eq_append_iff.mp e1 with ⟨a', hX, htQ⟩ | ⟨c', -, hy⟩
  swap
  · exact hty ⟨c', Q, by rw [hy, List.append_assoc]⟩
  have hlenX := congrArg List.length hX
  simp only [List.length_append, List.length_take] at hlenX
  have ha' : a' ≠ [] := by
    rintro rfl
    exact hty ⟨[], Q, by simpa using htQ⟩
  have ha'0 := List.length_pos_of_ne_nil ha'
  rcases List.append_eq_append_iff.mp e2 with ⟨u, hx, htQ'⟩ | ⟨c', hP, -⟩
  swap
  · have := congrArg List.length hP
    simp only [List.length_append] at this
    omega
  rcases List.append_eq_append_iff.mp htQ' with ⟨c, hu, -⟩ | ⟨ds, ht, he⟩
  · exact htx ⟨P, c, by rw [hx, hu, List.append_assoc]⟩
  have hlx := congrArg List.length hx
  simp only [List.length_append] at hlx
  have hj : o < u.length := by omega
  have hds : ds ≠ [] := by
    rintro rfl
    rw [List.append_nil] at ht
    exact htx ⟨P, [], by rw [List.append_nil, hx, ht]⟩
  have hP0 : P ≠ [] := by
    rintro rfl
    rw [List.nil_append] at hx
    exact hxt ⟨[], ds, by rw [List.nil_append, hx, ht]⟩
  have hy : y = t.drop (u.length - o) ++ Q := by
    have h1 : y.take o = u.drop (u.length - o) := by
      rw [← hdo, hx, List.length_append,
        show P.length + u.length - o = P.length + (u.length - o) by omega]
      simp
    conv_lhs => rw [← List.take_append_drop o y]
    rw [h1, he, ht, List.drop_append_of_le_length (by omega), List.append_assoc]
  have hQ0 : Q ≠ [] := by
    rintro rfl
    rw [List.append_nil] at hy
    exact hyt (hy ▸ (List.drop_suffix _ _).isInfix)
  have ht0 : t ≠ [] := by rw [ht]; simp [hds]
  -- `ov(x, t) ≥ |u|`
  have k1 : u.length ≤ overlap x t := by
    have := le_overlap_append (v := u) hP0 hds
    rwa [← hx, ← ht] at this
  -- `ov(t, y) ≥ |t| - |u| + o`
  have k2 : (t.drop (u.length - o)).length ≤ overlap t y := by
    have hne : t.take (u.length - o) ≠ [] := by
      simp only [ne_eq, List.take_eq_nil_iff, not_or]
      exact ⟨by omega, ht0⟩
    have := le_overlap_append (v := t.drop (u.length - o)) hne hQ0
    rwa [List.take_append_drop, ← hy] at this
  simp only [List.length_drop] at k2
  -- Together the two overlaps cover `t` and count the `o` shared letters twice.
  have hm := monge t t x y hyo hxo
  have hself := overlap_lt_left t ht0
  omega

/-! ### The invariant of the finished strings -/

/-- No working string of a run of MGREEDY is a factor of a finished string: it would fit the
periodic pattern of the finished string. -/
private theorem Inv.not_infix_fin {α : Type*} [DecidableEq α] {S L T : List (List α)}
    (hI : Inv S L T) {t z : List α} (ht : t ∈ T) (hz : z ∈ L) : ¬ z <:+: t :=
  fun h => hI.compatL t ht z hz ((compat_self t).infix h)

/-- What a run of MGREEDY with working list `L` and finished list `T` keeps true about `T`, beyond
the invariant `Inv` of the proof of `mgreedy_le_four_opt`: the finished strings are substring-free,
no finished string is a factor of a working string, and the overlaps of a finished string with a
working string, either way, are at most the self-overlap of the finished string. -/
private structure TInv {α : Type*} [DecidableEq α] (L T : List (List α)) : Prop where
  tfree : SubstringFree T
  finL : ∀ t ∈ T, ∀ z ∈ L, ¬ t <:+: z
  ovT : ∀ t ∈ T, ∀ z ∈ L, overlap t z ≤ overlap t t ∧ overlap z t ≤ overlap t t

private theorem tinv_nil {α : Type*} [DecidableEq α] (L : List (List α)) : TInv L [] where
  tfree _ hs := absurd hs List.not_mem_nil
  finL _ ht := absurd ht List.not_mem_nil
  ovT _ ht := absurd ht List.not_mem_nil

private theorem TInv.perm {α : Type*} [DecidableEq α] {L L' T : List (List α)}
    (hJ : TInv L T) (h : L.Perm L') : TInv L' T where
  tfree := hJ.tfree
  finL t ht z hz := hJ.finL t ht z (h.symm.subset hz)
  ovT t ht z hz := hJ.ovT t ht z (h.symm.subset hz)

private theorem tinv_merge {α : Type*} [DecidableEq α] {S T : List (List α)} {x y : List α}
    {rest : List (List α)} (hI : Inv S (x :: y :: rest) T) (hJ : TInv (x :: y :: rest) T) :
    TInv (mergeStr x y :: rest) T := by
  have hx : x ∈ x :: y :: rest := List.mem_cons_self
  have hy : y ∈ x :: y :: rest := List.mem_cons_of_mem _ List.mem_cons_self
  have hr : ∀ z ∈ rest, z ∈ x :: y :: rest := fun z hz =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)
  refine ⟨hJ.tfree, ?_, ?_⟩
  · intro t ht w hw
    rcases List.mem_cons.mp hw with hw | hw
    · rw [hw]
      exact not_infix_mergeStr (hJ.finL t ht x hx) (hJ.finL t ht y hy) (hI.not_infix_fin ht hx)
        (hI.not_infix_fin ht hy) (hJ.ovT t ht x hx).2 (hJ.ovT t ht y hy).1
    · exact hJ.finL t ht w (hr w hw)
  · intro t ht w hw
    rcases List.mem_cons.mp hw with hw | hw
    · have e1 : overlap t (mergeStr x y) = overlap t x := by
        rw [mergeStr_eq]
        exact overlap_append_right _ (hI.not_infix_fin ht hx)
      have e2 : overlap (mergeStr x y) t = overlap y t :=
        overlap_append_left _ (hI.not_infix_fin ht hy)
      rw [hw, e1, e2]
      exact ⟨(hJ.ovT t ht x hx).1, (hJ.ovT t ht y hy).2⟩
    · exact hJ.ovT t ht w (hr w hw)

private theorem tinv_finish {α : Type*} [DecidableEq α] {S T : List (List α)} {x : List α}
    {rest : List (List α)} (hI : Inv S (x :: rest) T) (hJ : TInv (x :: rest) T)
    (hmax : ∀ a ∈ x :: rest, ∀ b ∈ x :: rest, overlap a b ≤ overlap x x) :
    TInv rest (x :: T) := by
  have hx : x ∈ x :: rest := List.mem_cons_self
  have hr : ∀ z ∈ rest, z ∈ x :: rest := fun z hz => List.mem_cons_of_mem _ hz
  have hxr : x ∉ rest := (List.nodup_cons.mp hI.nodup).1
  refine ⟨?_, ?_, ?_⟩
  · intro s hs t ht hst
    rcases List.mem_cons.mp hs with hs | hs <;> rcases List.mem_cons.mp ht with ht | ht
    · rw [hs, ht]
    · rw [hs] at hst
      exact absurd hst (hI.not_infix_fin ht hx)
    · rw [ht] at hst
      exact absurd hst (hJ.finL s hs x hx)
    · exact hJ.tfree s hs t ht hst
  · intro t ht z hz
    rcases List.mem_cons.mp ht with ht | ht
    · rw [ht]
      exact not_infix_of_ne hI.free hx (hr z hz) (fun h => hxr (h ▸ hz))
    · exact hJ.finL t ht z (hr z hz)
  · intro t ht z hz
    rcases List.mem_cons.mp ht with ht | ht
    · rw [ht]
      exact ⟨hmax _ hx _ (hr z hz), hmax _ (hr z hz) _ hx⟩
    · exact hJ.ovT t ht z (hr z hz)

private theorem run_tinv {α : Type*} [DecidableEq α] {S L T R : List (List α)}
    (h : MGreedyReaches L T R) (hI : Inv S L T) (hJ : TInv L T) : TInv [] R := by
  induction h with
  | done T => exact hJ
  | mergeStep L T i j hij hmax R h ih =>
    have hp := perm_eraseTwo L hij
    have hmax' := forall_mem_of_forall_get hmax
    exact ih (inv_merge (hI.perm hp) fun a ha b hb =>
      hmax' a (hp.symm.subset ha) b (hp.symm.subset hb)) (tinv_merge (hI.perm hp) (hJ.perm hp))
  | finish L T i hmax R h ih =>
    have hp : L.Perm (L.get i :: L.eraseIdx i) := (List.getElem_cons_eraseIdx_perm i.isLt).symm
    have hmax' := forall_mem_of_forall_get hmax
    have hmax'' : ∀ a ∈ L.get i :: L.eraseIdx i, ∀ b ∈ L.get i :: L.eraseIdx i,
        overlap a b ≤ overlap (L.get i) (L.get i) := fun a ha b hb =>
      hmax' a (hp.symm.subset ha) b (hp.symm.subset hb)
    exact ih (inv_finish (hI.perm hp) hmax'') (tinv_finish (hI.perm hp) (hJ.perm hp) hmax'')

/-! ### An ordering of the finished strings with large overlaps -/

/-- If `f` is a prefix of `t` and occurs in `x` at position `a`, then the first `n ≤ |f|` letters of
`t` are the `n` letters of `x` from position `a` on. -/
private theorem take_eq_window {α : Type*} {x t f : List α} {a n : ℕ} (hp : f <+: t)
    (hA : (x.drop a).take f.length = f) (hn : n ≤ f.length) :
    t.take n = (x.drop a).take n := by
  obtain ⟨s, rfl⟩ := hp
  rw [List.take_append_of_le_length hn]
  conv_lhs => rw [← hA, List.take_take, min_eq_left hn]

/-- Two finished strings `t₀`, `t₁` starting with strings `f₀`, `f₁` of `S` that occur in `x` at
positions `a₀ ≤ a₁` overlap by at least `a₀ + ov(t₀, t₀) - a₁`: the end of `t₀` is the beginning
of the occurrence of `f₀`. -/
private theorem pair_bound {α : Type*} [DecidableEq α] {S : List (List α)}
    (hfree : SubstringFree S) {x t₀ t₁ f₀ f₁ : List α} {a₀ a₁ : ℕ} (hf₀S : f₀ ∈ S)
    (hf₁S : f₁ ∈ S) (hp₀ : f₀ <+: t₀) (hp₁ : f₁ <+: t₁) (ho₀ : overlap t₀ t₀ ≤ f₀.length)
    (hA₀ : (x.drop a₀).take f₀.length = f₀) (hA₁ : (x.drop a₁).take f₁.length = f₁)
    (hle : a₀ ≤ a₁) (hnot : ¬ t₁ <:+: t₀) :
    overlap t₀ t₀ + a₀ ≤ a₁ + overlap t₀ t₁ := by
  by_cases hk0 : overlap t₀ t₀ + a₀ ≤ a₁
  · omega
  rw [not_le] at hk0
  obtain ⟨k, hk⟩ : ∃ k, k = overlap t₀ t₀ + a₀ - a₁ := ⟨_, rfl⟩
  have ht₀ : t₀ ≠ [] := by
    rintro rfl
    rw [overlap_nil_left] at hk0
    omega
  have hlt₀ := overlap_lt_left t₀ ht₀
  have hkf₁ : k ≤ f₁.length := by
    by_contra hcon
    rw [not_le] at hcon
    have hw := window_infix hA₀ (s := a₁) (e := a₁ + f₁.length) hle (by omega)
    rw [show a₁ + f₁.length - a₁ = f₁.length by omega, hA₁] at hw
    have heq := hfree f₁ hf₁S f₀ hf₀S hw
    rw [heq] at hcon
    omega
  have heq : t₀.drop (t₀.length - k) = t₁.take k := by
    rw [show t₀.length - k = t₀.length - overlap t₀ t₀ + (overlap t₀ t₀ - k) by omega,
      ← List.drop_drop, drop_overlap, take_eq_window hp₀ hA₀ ho₀, take_eq_window hp₁ hA₁ hkf₁,
      List.drop_take, List.drop_drop, show overlap t₀ t₀ - (overlap t₀ t₀ - k) = k by omega,
      show a₀ + (overlap t₀ t₀ - k) = a₁ by omega]
  have hk₁ : k < t₁.length := by
    by_contra hcon
    rw [not_lt] at hcon
    rw [List.take_of_length_le hcon] at heq
    exact hnot (heq ▸ (List.drop_suffix _ _).isInfix)
  have := le_overlap (s := t₀) (t := t₁) (k := k) (by omega) heq
  omega

/-- Along an ordering of finished strings by the positions of their representatives in `x`,
the self-overlaps add up to at most `|x|` plus the overlaps of consecutive strings. -/
private theorem sorted_path {α : Type*} [DecidableEq α] {S T : List (List α)}
    (hfree : SubstringFree S) (htfree : SubstringFree T) {x : List α} {F : List α → List α}
    {A : List α → ℕ} (hFS : ∀ t ∈ T, F t ∈ S) (hFT : ∀ t ∈ T, F t <+: t)
    (hFov : ∀ t ∈ T, overlap t t ≤ (F t).length)
    (hA : ∀ t ∈ T, (x.drop (A t)).take (F t).length = F t ∧ A t + (F t).length ≤ x.length)
    (l : List (List α)) :
    ∀ t₀ : List α, (t₀ :: l).Pairwise (fun a b => A a ≤ A b) → (t₀ :: l).Nodup →
      (∀ t ∈ t₀ :: l, t ∈ T) →
      ((t₀ :: l).map fun t => overlap t t).sum + A t₀ ≤ x.length + pathOv (t₀ :: l) := by
  induction l with
  | nil =>
    intro t₀ _ _ hT
    have h1 := hFov t₀ (hT t₀ List.mem_cons_self)
    have h2 := (hA t₀ (hT t₀ List.mem_cons_self)).2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pathOv_singleton]
    omega
  | cons t₁ l ih =>
    intro t₀ hs hnd hT
    have h0 := hT t₀ List.mem_cons_self
    have h1 := hT t₁ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hrec := ih t₁ hs.of_cons hnd.of_cons fun t ht => hT t (List.mem_cons_of_mem _ ht)
    have hle : A t₀ ≤ A t₁ := List.rel_of_pairwise_cons hs List.mem_cons_self
    have hne : t₀ ≠ t₁ := fun h =>
      (List.nodup_cons.mp hnd).1 (by rw [h]; exact List.mem_cons_self)
    have hb := pair_bound hfree (hFS t₀ h0) (hFS t₁ h1) (hFT t₀ h0) (hFT t₁ h1) (hFov t₀ h0)
      (hA t₀ h0).1 (hA t₁ h1).1 hle (fun h => hne (htfree t₁ h1 t₀ h0 h).symm)
    simp only [List.map_cons, List.sum_cons, pathOv_cons, List.headD_cons] at hrec ⊢
    omega

section

variable {α : Type*} [DecidableEq α]

/-- **TGREEDY is a 3-approximation, the empty list included.** For a substring-free list $S$ of
strings without repetition, possibly empty, for every run of MGREEDY from $S$ with an empty
finished list that ends with the finished list $T$, and every result $r$ of a run of GREEDY on
$T$, $r$ is a common superstring of $S$ of length at most $3\,\mathrm{OPT}(S)$, where
$\mathrm{OPT}(S)$ is the length of a shortest common superstring of $S$.

The source states this bound for algorithm TGREEDY, which runs MGREEDY and then merges the
finished strings by GREEDY, on a set of strings that it assumes substring-free (Section 2;
Section 4, Theorem 11). Here the set is listed without repetition, and every run of the two
algorithms is covered, however they break ties. The case of the empty list is derived here: there
the run of MGREEDY finishes no string, and GREEDY has no result on an empty list, so the statement
holds vacuously.

Source: [A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, *Linear approximation of shortest
superstrings* (Section 4, Theorem 11)][blum1994linear]. -/
public theorem tgreedy_le_three_opt_of_nodup (S : List (List α)) (hnd : S.Nodup)
    (hfree : SubstringFree S) (T : List (List α)) (hT : MGreedyReaches S [] T) (r : List α)
    (hr : GreedyReaches T r) :
    IsSuperstring r S ∧ r.length ≤ 3 * optLength S := by
  have hI := run_inv hT (inv_init hnd hfree)
  have hJ := run_tinv hT (inv_init hnd hfree) (tinv_nil S)
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨z, hz, hsz⟩ := hI.cover s hs
    exact hsz.trans (greedy_infix hr z (hz.resolve_left List.not_mem_nil))
  obtain ⟨x, hx, hxlen⟩ := exists_opt S
  have hW := wt_le_length hT hnd hfree hx
  have h4 := (mgreedy_le_four_opt_of_nodup S hnd hfree T hT T (List.Perm.refl T)).2
  rw [List.length_flatten] at h4
  choose! F hFS hFT hFov using hI.prefT
  choose! A hA using fun t (ht : t ∈ T) => exists_window_of_infix (hx (F t) (hFS t ht))
  have key : ∀ π : List (List α), π.Perm T → π.Pairwise (fun a b => A a ≤ A b) →
      tlen T ≤ x.length + wt T + pathOv π := by
    intro π hp hs
    rw [← tlen_perm hp, ← wt_perm hp]
    cases π with
    | nil => simp [tlen]
    | cons t₀ l =>
      have := sorted_path hfree hJ.tfree hFS hFT hFov hA l t₀ hs (hp.nodup_iff.mpr hI.nodup_fin)
        fun t ht => hp.subset ht
      rw [tlen_eq_wt_add]
      omega
  have hs := List.pairwise_mergeSort (le := fun a b => decide (A a ≤ A b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) T
  have hp := List.mergeSort_perm T fun a b => decide (A a ≤ A b)
  have hK := key _ hp (hs.imp fun h => of_decide_eq_true h)
  have hG := greedy_half hr _ hp
  have ht4 : tlen T ≤ 4 * optLength S := h4
  omega

-- `hne` is kept from the wanted statement; `tgreedy_le_three_opt_of_nodup` does not need it.
set_option linter.unusedVariables false in
/-- **TGREEDY is a 3-approximation** (Blum, Jiang, Li, Tromp and Yannakakis 1994, Theorem 11): for
a nonempty, substring-free list `S` without repetition, for every run of MGREEDY from `S` with an
empty finished list that ends with the finished list `T`, and every result `r` of a run of GREEDY
on `T`, `r` is a common superstring of `S` of length at most `3 OPT(S)`.

Source: Blum, Jiang, Li, Tromp and Yannakakis (1994), Theorem 11. -/
@[nolint unusedArguments]
public theorem tgreedy_le_three_opt (S : List (List α)) (hne : S ≠ []) (hnd : S.Nodup)
    (hfree : SubstringFree S) (T : List (List α)) (hT : MGreedyReaches S [] T) (r : List α)
    (hr : GreedyReaches T r) :
    IsSuperstring r S ∧ r.length ≤ 3 * optLength S :=
  tgreedy_le_three_opt_of_nodup S hnd hfree T hT r hr

end

end WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted

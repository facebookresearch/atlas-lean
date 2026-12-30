/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.SewnColors

/-!
# The vertices of a sewn system of cut paths

Name a vertex by a position before an outward stem syllable or before a rim syllable. The end
of a stem is the first rim vertex; the two traversals have interchanged endpoint names. The
outer gaps link the bases of successive stems in a circle.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Ribbon

private inductive Walk {D V : Type*} (src dst : D → V) : V → List D → V → Prop
  | nil (x : V) : Walk src dst x [] x
  | cons (d : D) {l y} (h : Walk src dst (dst d) l y) : Walk src dst (src d) (d :: l) y

private theorem Walk.append {D V : Type*} {a b : D → V} {x y z : V} {l r : List D}
    (hl : Walk a b x l y) (hr : Walk a b y r z) : Walk a b x (l ++ r) z := by
  induction hl with
  | nil => exact hr
  | cons d h ih => exact .cons _ (ih hr)

private theorem Walk.map {D D' V : Type*} {a b : D → V} {a' b' : D' → V} {x y : V}
    {l : List D} (hl : Walk a b x l y) (f : D → D') (ha : ∀ d, a' (f d) = a d)
    (hb : ∀ d, b' (f d) = b d) : Walk a' b' x (l.map f) y := by
  induction hl with
  | nil => exact .nil _
  | cons d h ih => exact ha d ▸ Walk.cons _ (hb d ▸ ih)

private theorem Walk.flip {D V : Type*} {a b : D → V} {x y : V} {l : List D} (hl : Walk a b x l y) :
    Walk b a y l.reverse x := by
  induction hl with
  | nil => exact .nil _
  | cons d h ih => simpa only [List.reverse_cons] using ih.append (.cons d (.nil _))

private theorem fin_walk {D V : Type*} (a b : D → V) (n : ℕ) (v : Fin (n + 1) → V)
    (f : Fin n → List D) (h : ∀ i : Fin n, Walk a b (v i.castSucc) (f i) (v i.succ)) :
    Walk a b (v 0) ((List.finRange n).flatMap f) (v (Fin.last n)) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    exact (h 0).append (ih (fun j ↦ v j.succ) (fun j ↦ f j.succ) (fun j ↦ h j.succ))

private theorem Walk.nil_eq {D V : Type*} {a b : D → V} {x y : V} (h : Walk a b x [] y) : x = y :=
  by cases h; rfl

private theorem Walk.chain {D V : Type*} {a b : D → V} {x y : V} {l : List D} (h : Walk a b x l y) :
    l.IsChain (fun i j ↦ b i = a j) ∧ (∀ i ∈ l.head?, a i = x) ∧ (∀ i ∈ l.getLast?, b i = y) := by
  induction h with
  | nil => simp
  | @cons d l y h ih =>
    refine ⟨List.isChain_cons.mpr ⟨fun j hj ↦ (ih.2.1 j hj).symm, ih.1⟩, by simp, ?_⟩
    cases l with
    | nil => simpa using h.nil_eq
    | cons j js => simpa using ih.2.2

private theorem Walk.cyclic_next {D V : Type*} [DecidableEq D] {a b : D → V} {x : V} {l : List D}
    (h : Walk a b x l x) (hn : l.Nodup) {d : D} (hd : d ∈ l) : a (l.formPerm d) = b d := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  by_cases hs : i + 1 < l.length
  · rw [List.formPerm_apply_lt_getElem _ hn i hs]; exact (h.chain.1.getElem i hs).symm
  · obtain ⟨j, js, rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro e; simp [e] at hi)
    obtain rfl : i = js.length := by simp only [List.length_cons] at hi hs; omega
    rw [List.formPerm_apply_getElem_length]
    have h₁ := h.chain.2.1 j (by simp)
    have h₂ := h.chain.2.2 _ (List.getLast?_eq_some_getLast (List.cons_ne_nil j js))
    rw [List.getElem_cons_length rfl]
    exact h₁.trans h₂.symm

/-- Vertex names that survive identifications of all oppositely traversed stem edges. -/
public abbrev SewnVertex {n : ℕ} (s r : Fin n → ℕ) := (Σ i, Fin (s i)) ⊕ (Σ i, Fin (r i))

variable {n : ℕ} {s r : Fin n → ℕ}

/-- Vertex along an outward conjugator; its last point is the first point on the rim. -/
@[expose] public def alongStem (hr : ∀ i, 0 < r i) (i : Fin n) : Fin (s i + 1) → SewnVertex s r :=
  Fin.snoc (fun j ↦ .inl ⟨i, j⟩) (.inr ⟨i, ⟨0, hr i⟩⟩)

/-- Vertex of the sewn map at the start of the indicated segment of the cut boundary. -/
@[expose] public def sourceV (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i) : CutDart s r → SewnVertex s r
  | ⟨i, .inl _⟩ => .inl ⟨(finRotate n).symm i, ⟨0, hs _⟩⟩
  | ⟨i, .inr (.inl (false, j))⟩ => .inl ⟨i, j⟩
  | ⟨i, .inr (.inl (true, j))⟩ => alongStem hr i j.succ
  | ⟨i, .inr (.inr j)⟩ => .inr ⟨i, j⟩

private def targetV (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i) : CutDart s r → SewnVertex s r
  | ⟨i, .inl _⟩ => .inl ⟨i, ⟨0, hs i⟩⟩
  | ⟨i, .inr (.inl (false, j))⟩ => alongStem hr i j.succ
  | ⟨i, .inr (.inl (true, j))⟩ => .inl ⟨i, j⟩
  | ⟨i, .inr (.inr j)⟩ => .inr ⟨i, finRotate (r i) j⟩

private theorem fin_single {D V : Type*} (a b : D → V) (k : ℕ) (v : Fin (k + 1) → V)
    (f : Fin k → D) (ha : ∀ i, a (f i) = v i.castSucc) (hb : ∀ i, b (f i) = v i.succ) :
    Walk a b (v 0) ((List.finRange k).map f) (v (Fin.last k)) := by
  have h := fin_walk a b k v (fun i ↦ [f i]) (fun i ↦ by
    rw [← ha, ← hb]; exact .cons _ (.nil _))
  have eq (l : List (Fin k)) : l.flatMap (fun i ↦ [f i]) = l.map f := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih]
  exact eq _ ▸ h

private def wrap {k : ℕ} (hk : 0 < k) : Fin (k + 1) → Fin k := Fin.snoc id ⟨0, hk⟩

private theorem wrap_zero {k : ℕ} (hk : 0 < k) : wrap hk 0 = ⟨0, hk⟩ :=
  Fin.snoc_castSucc _ _ (⟨0, hk⟩ : Fin k)

private theorem wrap_cast {k : ℕ} (hk : 0 < k) (i : Fin k) : wrap hk i.castSucc = i :=
  Fin.snoc_castSucc _ _ i

private theorem wrap_last {k : ℕ} (hk : 0 < k) : wrap hk (Fin.last k) = ⟨0, hk⟩ :=
  Fin.snoc_last _ _

private theorem wrap_succ {k : ℕ} (hk : 0 < k) (i : Fin k) : wrap hk i.succ = finRotate k i := by
  by_cases h : i.val + 1 < k
  · have eq : i.succ = (⟨i.val + 1, h⟩ : Fin k).castSucc := Fin.ext rfl
    rw [eq, wrap, Fin.snoc_castSucc]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact (finRotate_of_lt (k := i.val) (by omega)).symm
  · have eq : i.succ = Fin.last k := Fin.ext (by dsimp; omega)
    rw [eq, wrap, Fin.snoc_last]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain rfl : i = Fin.last k := Fin.ext (by dsimp; omega)
    exact finRotate_last.symm

private theorem get_rotate {D : Type*} [DecidableEq D] (l : List D) (hl : l.Nodup)
    (i : Fin l.length) : l.formPerm (l.get i) = l.get (finRotate l.length i) := by
  have nz : NeZero l.length := ⟨Nat.ne_zero_of_lt i.isLt⟩
  rw [finRotate_apply]
  change l.formPerm l[i.val] = l[(i + 1).val]
  rw [List.formPerm_apply_getElem _ hl]
  congr 1
  simp [Fin.val_add, Nat.add_mod_mod]

/-- Replace every occurrence in a cyclic word by a segment followed by its neutral chord. The
specified two-step successor then reads precisely the expanded circuit. -/
public theorem paired_circuit {D E : Type*} [DecidableEq D] [DecidableEq E] (l : List D)
    (hl : l.Nodup) (u v : D → E) (p : Equiv.Perm E) (h₁ : ∀ d ∈ l, p (u d) = v d)
    (h₂ : ∀ d ∈ l, p (v d) = u (l.formPerm d)) :
    let ds := l.flatMap (fun d ↦ [u d, v d])
    ds.Nodup → ∀ e ∈ ds, ds.formPerm e = p e := by
  intro ds hd e he
  have hn : 0 < l.length := List.length_pos_iff.mpr (by rintro rfl; exact List.not_mem_nil he)
  let pt (t : Fin (l.length + 1)) := u (l.get (wrap hn t))
  have step (i : Fin l.length) :
      Walk id p (pt i.castSucc) [u (l.get i), v (l.get i)] (pt i.succ) := by
    simp only [pt, wrap_cast, wrap_succ, ← get_rotate l hl]
    apply Walk.cons
    rw [h₁ _ (l.get_mem i)]
    apply Walk.cons
    rw [h₂ _ (l.get_mem i)]
    exact .nil _
  have h := fin_walk id p l.length pt _ step
  have eql : (List.finRange l.length).flatMap (fun i ↦ [u (l.get i), v (l.get i)]) = ds := by
    calc _ = ((List.finRange l.length).map l.get).flatMap (fun d ↦ [u d, v d]) :=
          (List.flatMap_map l.get _ _).symm
         _ = _ := congrArg (List.flatMap (fun d ↦ [u d, v d])) (List.map_get_finRange l)
  rw [eql] at h
  have close : pt (Fin.last l.length) = pt 0 := by simp only [pt, wrap_last, wrap_zero]
  rw [close] at h
  exact h.cyclic_next hd he

/-- An injected finite range traversed backwards follows the inverse cyclic rotation. -/
public theorem inverse_range_circuit {D : Type*} [DecidableEq D] {k : ℕ} (f : Fin k → D)
    (hf : Function.Injective f) (i : Fin k) :
    ((List.finRange k).map f).reverse.formPerm (f i) = f ((finRotate k).symm i) := by
  let l := (List.finRange k).map f
  have hl : l.Nodup := (List.nodup_finRange k).map hf
  have fwd (j : Fin k) : l.formPerm (f j) = f (finRotate k j) := by
    let e : Fin l.length ≃ Fin k := finCongr (by simp [l])
    have atIdx (j : Fin l.length) : l.get j = f (e j) := by
      simp [l, e, List.get_eq_getElem]; rfl
    have commute (j : Fin l.length) : e (finRotate l.length j) = finRotate k (e j) := by
      apply Fin.ext
      simp [finRotate_apply, Fin.val_add, e, l]
    have h := get_rotate l hl (e.symm j)
    simpa only [atIdx, e.apply_symm_apply, commute] using h
  rw [List.formPerm_reverse]
  change l.formPerm.symm (f i) = f ((finRotate k).symm i)
  apply l.formPerm.symm_apply_eq.mpr
  rw [fwd, Equiv.apply_symm_apply]

private theorem section_walk (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i) (i : Fin n) :
    Walk (sourceV hs hr) (targetV hs hr)
      (.inl ⟨(finRotate n).symm i, ⟨0, hs _⟩⟩)
      ((sectionDarts (s i) (r i)).map (Sigma.mk i)) (.inl ⟨i, ⟨0, hs i⟩⟩) := by
  let a := sourceV hs hr
  let b := targetV hs hr
  let forward (j : Fin (s i)) : CutDart s r := ⟨i, .inr (.inl (false, j))⟩
  let back (j : Fin (s i)) : CutDart s r := ⟨i, .inr (.inl (true, j))⟩
  let rim (j : Fin (r i)) : CutDart s r := ⟨i, .inr (.inr j)⟩
  have s₀ : alongStem hr i 0 = .inl ⟨i, ⟨0, hs i⟩⟩ := Fin.snoc_castSucc _ _ (⟨0, hs i⟩ : Fin (s i))
  have s_cast (j : Fin (s i)) : alongStem hr i j.castSucc = Sum.inl ⟨i, j⟩ :=
    Fin.snoc_castSucc _ _ j
  have hb := fin_single a b (s i) (alongStem hr i) forward (fun j ↦ (s_cast j).symm) (fun _ ↦ rfl)
  have hc := fin_single b a (s i) (alongStem hr i) back (fun j ↦ (s_cast j).symm) (fun _ ↦ rfl)
  have rr := fin_single a b (r i) (fun j ↦ Sum.inr (Sigma.mk i (wrap (hr i) j))) rim
    (fun j ↦ by simp only [wrap_cast]; rfl) (fun j ↦ by simp only [wrap_succ]; rfl)
  rw [s₀] at hb hc
  simp only [wrap_zero, wrap_last] at rr
  have send : alongStem hr i (Fin.last (s i)) = Sum.inr ⟨i, ⟨0, hr i⟩⟩ := Fin.snoc_last _ _
  rw [send] at hb hc
  have chain := (hb.append rr).append hc.flip
  have full := Walk.cons (src := a) (dst := b) (⟨i, .inl ()⟩ : CutDart s r) chain
  have agap : a (⟨i, .inl ()⟩ : CutDart s r) = .inl ⟨(finRotate n).symm i, ⟨0, hs _⟩⟩ := rfl
  rw [agap] at full
  simpa only [sectionDarts, List.map_cons, List.map_append, List.map_map, List.map_reverse,
    Function.comp_def, forward, back, rim, a, b] using full

private theorem sewn_walk (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i) (hn : 0 < n) :
    ∃ x, Walk (sourceV hs hr) (targetV hs hr) x (cutDarts s r) x := by
  let base (i : Fin n) : SewnVertex s r := .inl ⟨i, ⟨0, hs i⟩⟩
  let pos (j : Fin (n + 1)) := base ((finRotate n).symm (wrap hn j))
  have h := fin_walk (sourceV hs hr) (targetV hs hr) n pos
    (fun i ↦ (sectionDarts (s i) (r i)).map (Sigma.mk i)) (fun i ↦ by
      simpa only [pos, wrap_succ, wrap_cast, Equiv.symm_apply_apply] using section_walk hs hr i)
  exact ⟨pos 0, by simpa only [pos, wrap_zero, wrap_last, cutDarts] using h⟩

/-- Rotate a dart around its terminal vertex in the assembled map. -/
@[expose] public noncomputable def namedVertexPerm (s r : Fin n → ℕ)
    (arcs : List (Band (CutDart s r))) : Equiv.Perm (PatchDart (stemBands s r)) :=
  patchVertexPerm (stemBands s r) arcs (borderList s r) (cutDarts s r).formPerm (borderOrder s r)

/-- Read the vertex name on every vertex cycle, including both kinds of corner needed at
an endpoint of a turn: the incoming neutral arc and the incoming exterior dart. -/
public theorem named_vertex_projection (hn : 0 < n) (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i)
    (arcs : List (Band (CutDart s r))) (ha : Separate arcs) (hcov : ∀ d, ∃ e ∈ arcs, d ∈ ends e) :
    ∃ m : Quotient (Equiv.Perm.SameCycle.setoid (namedVertexPerm s r arcs)) → SewnVertex s r,
      Function.Surjective m ∧
      (∀ j, m (Quotient.mk _ (.inr (.inl j))) = sourceV hs hr (pairing arcs j)) ∧
      ∀ o, m (Quotient.mk _ (.inr (.inr o))) = sourceV hs hr o.val := by
  let src := sourceV hs hr
  let dst := targetV hs hr
  let b := (cutDarts s r).formPerm
  obtain ⟨v, walk⟩ := sewn_walk hs hr hn
  have jump (d : CutDart s r) : src (b d) = dst d :=
    walk.cyclic_next (cutDarts_nodup ..) (mem_cutDarts _ _ d)
  have hst (e : Band (CutDart s r)) (he : e ∈ stemBands s r) :
      src (b e.val.1) = src e.val.2 ∧ src (b e.val.2) = src e.val.1 := by
    obtain ⟨i, _, he'⟩ := List.mem_flatMap.mp he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he'
    rw [jump, jump]
    exact ⟨rfl, rfl⟩
  have hri (o : Border (stemBands s r)) : src (b ((borderOrder s r o).val)) = src o.val := by
    rw [jump]
    obtain ⟨p, rfl⟩ := (borderNames s r).symm.surjective o
    rw [borderOrder_step]
    rcases p with i | ⟨i, j⟩
    · change dst ((borderNames s r).symm (.inl ((finRotate n).symm i))).val = _
      rw [borderNames_gap, borderNames_gap]; rfl
    · change dst ((borderNames s r).symm (.inr ⟨i, (finRotate (r i)).symm j⟩)).val = _
      rw [borderNames_rim, borderNames_rim]
      change (Sum.inr ⟨i, finRotate (r i) ((finRotate (r i)).symm j)⟩ : SewnVertex s r) =
        .inr ⟨i, j⟩
      rw [Equiv.apply_symm_apply]
  have surj : Function.Surjective src := by
    rintro (⟨i, j⟩ | ⟨i, j⟩)
    · exact ⟨⟨i, .inr (.inl (false, j))⟩, rfl⟩
    · exact ⟨⟨i, .inr (.inr j)⟩, rfl⟩
  exact patch_vertex_projection _ arcs (separate_stemBands s r) ha (borderList s r)
    (borderList_nodup s r) (borderList_full s r) hcov b (borderOrder s r) src surj hst hri

/-- After actual oppositely oriented stem pairs are sewn, there are at least as many vertex
cycles as the total number of outward stem positions plus the number of rim positions. -/
public theorem named_vertex_bound (hn : 0 < n) (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i)
    (arcs : List (Band (CutDart s r))) (ha : Separate arcs) (hcov : ∀ d, ∃ e ∈ arcs, d ∈ ends e) :
    (∑ i, s i) + (∑ i, r i) ≤ patchVertexCount (stemBands s r) arcs (borderList s r)
      (cutDarts s r).formPerm (borderOrder s r) := by
  obtain ⟨m, onto, _, _⟩ := named_vertex_projection hn hs hr arcs ha hcov
  have h := Nat.card_le_card_of_surjective m onto
  change Nat.card (SewnVertex s r) ≤ patchVertexCount _ _ _ _ _ at h
  simpa [SewnVertex, Nat.card_eq_fintype_card, Fintype.card_sigma] using h

end MathlibExt.GroupTheory.WiegoldNormalRank

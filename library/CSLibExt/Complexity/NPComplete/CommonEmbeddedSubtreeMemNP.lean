/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CommonEmbeddedSubtreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# COMMON EMBEDDED SUBTREE belongs to NP

This module proves `commonEmbeddedSubtree_mem_NP`: COMMON EMBEDDED SUBTREE belongs to NP.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.CommonEmbeddedSubtree

open UnorderedTreeEditDistance (LabeledForest ofList)

/-! ### Climbing lists -/

/-- `L` gives each node the node followed by the list of its parent, or the node alone for a
root. -/
private def Climbs (F : LabeledForest) (L : Fin F.n → List ℕ) : Prop :=
  ∀ j, L j = j.val :: (F.parent j).elim [] L

private theorem climbs_induction {F : LabeledForest} {L : Fin F.n → List ℕ} (hL : Climbs F L)
    {p : Fin F.n → Prop} (h : ∀ j, (∀ z, F.parent j = some z → p z) → p j) (j : Fin F.n) : p j := by
  induction j using (measure fun j => (L j).length).wf.induction with
  | _ j ih => exact h j fun z hz => ih z (by
      change (L z).length < (L j).length
      rw [hL j, hz, Option.elim_some, List.length_cons]
      exact Nat.lt_succ_self _)

private theorem ancestor_iff {F : LabeledForest} {L : Fin F.n → List ℕ} (hL : Climbs F L)
    (x y : Fin F.n) : IsAncestor F x y ↔ x.val ∈ (L y).tail := by
  constructor
  · intro h
    induction h using Relation.TransGen.head_induction_on with
    | single h =>
      rw [hL _, h, Option.elim_some, List.tail_cons, hL x]
      exact List.mem_cons_self
    | head h _ ih =>
      rw [hL _, h, Option.elim_some, List.tail_cons]
      exact List.mem_of_mem_tail ih
  · induction y using climbs_induction hL with
    | _ y ih =>
      intro h
      rw [hL y] at h
      cases hp : F.parent y with
      | none => simp [hp] at h
      | some z =>
        rw [hp, Option.elim_some, List.tail_cons, hL z] at h
        rcases List.mem_cons.mp h with h | h
        · exact .single (by rw [hp, Fin.ext h])
        · exact .head hp (ih z hp (by rwa [hL z]))

private theorem isTree {F : LabeledForest} {L : Fin F.n → List ℕ} (hL : Climbs F L)
    {r : Fin F.n} (hr : F.parent r = none) (hall : ∀ k, r.val ∈ L k) : F.IsTree := by
  refine ⟨fun x => ?_, r, hr, fun k hk => ?_⟩
  · induction x using climbs_induction hL with
    | _ x ih =>
      intro hx
      obtain ⟨z, hz, h⟩ := Relation.TransGen.head'_iff.mp hx
      exact ih z hz (.tail' h hz)
  · have h := hall k
    rw [hL k, hk] at h
    exact (Fin.ext (by simpa using h)).symm

private theorem root_mem {F : LabeledForest} {L : Fin F.n → List ℕ} (hL : Climbs F L)
    (ht : F.IsTree) {r : Fin F.n} (hr : F.parent r = none) (k : Fin F.n) : r.val ∈ L k := by
  induction k using climbs_induction hL with
  | _ k ih =>
    rw [hL k]
    cases hp : F.parent k with
    | none => simp [ht.2.unique hr hp]
    | some z => exact List.mem_cons_of_mem _ (ih z hp)

private theorem exists_climbs {F : LabeledForest} (ha : F.Acyclic) : ∃ L, Climbs F L := by
  let R (z j : Fin F.n) : Prop := Relation.TransGen (fun a b => F.parent a = some b) j z
  have : IsTrans _ R := ⟨fun _ _ _ h h' => h'.trans h⟩
  have : Std.Irrefl R := ⟨ha⟩
  have wf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  refine ⟨wf.fix fun j ih => j.val :: match h : F.parent j with
    | none => []
    | some z => ih z (.single h), fun j => ?_⟩
  rw [wf.fix_eq]
  congr 1
  split <;> simp [*]

/-- In an acyclic forest the entries of a climbing list are distinct nodes. -/
private theorem climbs_nodup {F : LabeledForest} {L : Fin F.n → List ℕ} (hL : Climbs F L)
    (ha : F.Acyclic) (j : Fin F.n) : (L j).Nodup ∧ ∀ v ∈ L j, v < F.n := by
  induction j using climbs_induction hL with
  | _ j ih =>
    have hj : j.val ∉ (L j).tail := fun h => ha j ((ancestor_iff hL j j).mpr h)
    rw [hL j] at hj ⊢
    cases hp : F.parent j with
    | none => simp
    | some z =>
      rw [hp] at hj
      exact ⟨List.nodup_cons.mpr ⟨hj, (ih z hp).1⟩, List.forall_mem_cons.mpr ⟨j.isLt, (ih z hp).2⟩⟩

/-! ### Tables of forests -/

/-- The table of a forest: the parent code (`0` for none and `k + 1` for the parent `k`) and the
label of each node. -/
private def table (F : LabeledForest) : List (ℕ × ℕ) :=
  List.ofFn fun y => ((F.parent y).elim 0 fun z => z.val + 1, F.label y)

private theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (j : Fin n) (d : α) :
    (List.ofFn f).getD j.val d = f j := by
  simp [List.getD_eq_getElem?_getD]

private theorem table_ofList {t : List (ℕ × ℕ)} (hv : ∀ p ∈ t, p.1 ≤ t.length) :
    table (ofList t) = t := by
  refine List.ext_getElem List.length_ofFn fun k _ hk => ?_
  have h := hv _ (List.getElem_mem hk)
  simp only [table, List.getElem_ofFn]
  refine Prod.ext ?_ rfl
  cases hc : t[k].1 with
  | zero => simp [ofList, hc]
  | succ c => simp [ofList, hc, show c < t.length by omega]

/-! ### The certificate -/

/-- The table `t` against the lists `S`: no parent code exceeds the number of nodes, each node `k`
has the list that starts with `k` and goes on with the list of its parent, and some root lies in
the lists of all nodes. -/
private def treeOk (t : List (ℕ × ℕ)) (S : List (List ℕ)) : Bool :=
  t.all (fun p => decide (p.1 ≤ t.length)) &&
    (List.range t.length).all (fun k =>
      decide (S.getD k [] = k :: ([] :: S).getD (t.getD k (0, 0)).1 [])) &&
    (List.range t.length).any fun r => decide ((t.getD r (0, 0)).1 = 0) &&
      (List.range t.length).all fun k => decide (r ∈ S.getD k [])

/-- The table `t` passes `treeOk` with the lists `b.1`, and `b.2` lists the images of an embedding
into `t` of the common tree, which has the table `a.1` and the climbing lists `a.2`: images are
nodes, labels agree, different nodes have different images, and `x` is in the tail of the list of
`y` exactly when the image of `x` is in the tail of the list of the image of `y`. -/
private def embOk (t : List (ℕ × ℕ)) (a : List (ℕ × ℕ) × List (List ℕ))
    (b : List (List ℕ) × List ℕ) : Bool :=
  treeOk t b.1 && (List.range a.1.length).all fun x =>
    decide (b.2.getD x 0 < t.length) &&
      decide ((a.1.getD x (0, 0)).2 = (t.getD (b.2.getD x 0) (0, 0)).2) &&
      (List.range a.1.length).all fun y =>
        (!decide (b.2.getD x 0 = b.2.getD y 0) || decide (x = y)) &&
          decide (decide (x ∈ (a.2.getD y []).tail) =
            decide (b.2.getD x 0 ∈ (b.1.getD (b.2.getD y 0) []).tail))

/-- An instance: the trees `T₁` and `T₂`, and the bound `K`. -/
private abbrev Inst := CommonEmbeddedSubtreeInstance

/-- A certificate: the table and the climbing lists of the common tree, then for `T₁` and for `T₂`
the climbing lists and the images of the nodes of the common tree. -/
private abbrev Cert :=
  (List (ℕ × ℕ) × List (List ℕ)) × (List (List ℕ) × List ℕ) × (List (List ℕ) × List ℕ)

/-- The check of a certificate: `0 < K`, the common tree is a tree with at least `K` nodes, and it
embeds into `T₁` and into `T₂`. -/
private def check (z : Inst × Cert) : Bool :=
  decide (0 < z.1.2.2) && decide (z.1.2.2 ≤ z.2.1.1.length) && treeOk z.2.1.1 z.2.1.2 &&
    embOk z.1.1 z.2.1 z.2.2.1 && embOk z.1.2.1 z.2.1 z.2.2.2

private theorem treeOk_table {F : LabeledForest} {S : List (List ℕ)} :
    treeOk (table F) S = true ↔ Climbs F (fun j => S.getD j.val []) ∧
      ∃ r, F.parent r = none ∧ ∀ k : Fin F.n, r.val ∈ S.getD k.val [] := by
  have hv : ∀ p ∈ table F, p.1 ≤ F.n := by
    intro p hp
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hp
    cases F.parent y with
    | none => exact Nat.zero_le _
    | some z => exact z.isLt
  have hget (j : Fin F.n) := getD_ofFn (fun y => ((F.parent y).elim 0 fun z => z.val + 1,
    F.label y)) j (0, 0)
  simp only [treeOk, show (table F).length = F.n from List.length_ofFn, Bool.and_eq_true,
    List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨-, h⟩, r, hr, h0, hrm⟩
    refine ⟨fun j => (h j j.isLt).trans ?_, ⟨r, hr⟩, ?_, fun k => hrm k k.isLt⟩
    · rw [table, hget]
      cases F.parent j <;> rfl
    · rw [table, hget ⟨r, hr⟩] at h0
      cases hp : F.parent ⟨r, hr⟩ <;> simp_all
  · rintro ⟨h, r, hr, hrm⟩
    refine ⟨⟨hv, fun k hk => (h ⟨k, hk⟩).trans ?_⟩, r, r.isLt, ?_, fun k hk => hrm ⟨k, hk⟩⟩
    · rw [table, hget ⟨k, hk⟩]
      cases F.parent ⟨k, hk⟩ <;> rfl
    · rw [table, hget, hr]
      rfl

private theorem tree_sound {t : List (ℕ × ℕ)} {S : List (List ℕ)} (h : treeOk t S = true) :
    (∀ p ∈ t, p.1 ≤ t.length) ∧ Climbs (ofList t) (fun j => S.getD j.val []) ∧
      (ofList t).IsTree := by
  have hv : ∀ p ∈ t, p.1 ≤ t.length := by
    simp only [treeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  rw [← table_ofList hv, treeOk_table] at h
  obtain ⟨hL, r, hr, hrm⟩ := h
  exact ⟨hv, hL, isTree hL hr hrm⟩

private theorem emb_sound {t : List (ℕ × ℕ)} {a : List (ℕ × ℕ) × List (List ℕ)}
    {b : List (List ℕ) × List ℕ} (ha : Climbs (ofList a.1) fun j => a.2.getD j.val [])
    (h : embOk t a b = true) : Embeds (ofList a.1) (ofList t) := by
  have hget (t : List (ℕ × ℕ)) (j : Fin (ofList t).n) :
      (ofList t).label j = (t.getD j.val (0, 0)).2 :=
    congrArg Prod.snd (List.getD_eq_getElem t (0, 0) j.isLt).symm
  simp only [embOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_decide] at h
  obtain ⟨ht, h⟩ := h
  refine ⟨fun x => ⟨b.2.getD x.val 0, (h x x.isLt).1.1⟩, fun x y hxy => ?_, fun x => ?_,
    fun x y => ?_⟩
  · exact Fin.ext (((h x x.isLt).2 y y.isLt).1.resolve_left
      (not_not.mpr (congrArg Fin.val hxy)))
  · rw [hget, hget]
    exact (h x x.isLt).1.2
  · rw [ancestor_iff ha, ancestor_iff (tree_sound ht).2.1]
    exact ((h x x.isLt).2 y y.isLt).2

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (size_le_self)

private theorem sound (i : Inst) (c : Cert) (h : check (i, c) = true) :
    WellFormed i ∧ CommonEmbeddedSubtreeFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hK, hsz⟩, h⟩, h₁⟩, h₂⟩ := h
  obtain ⟨-, hL, ht⟩ := tree_sound h
  have tree {t b} (h : embOk t c.1 b = true) := tree_sound (Bool.and_eq_true_iff.mp h).1
  exact ⟨⟨⟨(tree h₁).1, (tree h₂).1, (tree h₁).2.2, (tree h₂).2.2⟩, hK⟩, ofList c.1.1, ht, hsz,
    emb_sound hL h₁, emb_sound hL h₂⟩

/-! ### Completeness -/

private theorem length_encode_nats_le {X : ℕ} {l : List ℕ} (hl : l.length ≤ X)
    (h : ∀ v ∈ l, v < X) : (bitEncode l).length ≤ X * (2 * X + 1) :=
  (PolyRaw.length_encode_list_le l X fun v hv => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (size_le_self v).trans (h v hv).le).trans (Nat.mul_le_mul_right _ hl)

/-- A tree `F` with at most `X` nodes has climbing lists that pass `treeOk` with its table and whose
encoding has length at most `X * (2 * (X * (2 * X + 1)) + 1)`. -/
private theorem tree_complete {F : LabeledForest} (ht : F.IsTree) {X : ℕ} (hX : F.n ≤ X) :
    ∃ S : List (List ℕ), treeOk (table F) S = true ∧ Climbs F (fun j => S.getD j.val []) ∧
      (bitEncode S).length ≤ X * (2 * (X * (2 * X + 1)) + 1) := by
  obtain ⟨L, hL⟩ := exists_climbs ht.1
  have hS : (fun j : Fin F.n => (List.ofFn L).getD j.val []) = L :=
    funext fun j => getD_ofFn L j []
  have hC : Climbs F (fun j => (List.ofFn L).getD j.val []) := by rwa [hS]
  obtain ⟨r, hr, -⟩ := ht.2
  refine ⟨List.ofFn L, treeOk_table.mpr ⟨hC, r, hr, root_mem hC ht hr⟩, hC,
    (PolyRaw.length_encode_list_le _ (X * (2 * X + 1)) fun s hs => ?_).trans
      (Nat.mul_le_mul_right _ (by rwa [List.length_ofFn]))⟩
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
  obtain ⟨hd, hlt⟩ := climbs_nodup hL ht.1 j
  refine length_encode_nats_le (.trans ?_ hX) fun v hv => (hlt v hv).trans_le hX
  simpa using (hd.subperm fun v hv => List.mem_range.mpr (hlt v hv)).length_le

/-- Let `t` be a table with at most `X` rows and no parent code above its length, whose forest is a
tree. If a forest `G` with climbing lists `S'` embeds into it, then `embOk` accepts, for `t` and the
table of `G` with `S'`, some `b` whose encoding has length at most
`2 * (X * (2 * (X * (2 * X + 1)) + 1)) + 1 + X * (2 * X + 1)`. -/
private theorem emb_complete {t : List (ℕ × ℕ)} (hv : ∀ p ∈ t, p.1 ≤ t.length)
    (ht : (ofList t).IsTree) {G : LabeledForest} {S' : List (List ℕ)}
    (hG : Climbs G fun j => S'.getD j.val []) (he : Embeds G (ofList t)) {X : ℕ}
    (hX : t.length ≤ X) : ∃ b : List (List ℕ) × List ℕ, embOk t (table G, S') b = true ∧
      (bitEncode b).length ≤ 2 * (X * (2 * (X * (2 * X + 1)) + 1)) + 1 + X * (2 * X + 1) := by
  obtain ⟨f, hi, hl, hf⟩ := he
  obtain ⟨S, hS, hL, hb⟩ := tree_complete ht hX
  rw [table_ofList hv] at hS
  have hget (x : Fin G.n) : (List.ofFn fun x => (f x).val).getD x.val 0 = (f x).val :=
    getD_ofFn _ x 0
  refine ⟨(S, List.ofFn fun x => (f x).val), ?_, ?_⟩
  · simp only [embOk, hS, show (table G).length = G.n from List.length_ofFn, Bool.true_and,
      List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_decide]
    intro x hx
    rw [hget ⟨x, hx⟩]
    refine ⟨⟨(f _).isLt, ?_⟩, fun y hy => ?_⟩
    · rw [table, getD_ofFn _ ⟨x, hx⟩, List.getD_eq_getElem _ _ (f ⟨x, hx⟩).isLt]
      exact hl _
    · rw [hget ⟨y, hy⟩]
      refine ⟨?_, (ancestor_iff hG ⟨x, hx⟩ ⟨y, hy⟩).symm.trans
        ((hf _ _).trans (ancestor_iff hL _ _))⟩
      by_cases h : f ⟨x, hx⟩ = f ⟨y, hy⟩
      · exact .inr (congrArg Fin.val (hi h))
      · exact .inl fun h' => h (Fin.ext h')
  · have hn : G.n ≤ X := by
      simpa using (Fintype.card_le_of_injective f hi).trans (Fintype.card_fin _ ▸ hX)
    have := length_encode_nats_le (l := List.ofFn fun x => (f x).val) (by simpa) fun v hv => by
      obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hv
      exact (f x).isLt.trans_le hX
    rw [PolyRaw.length_encode_prod]
    dsimp only
    omega

/-- A well-formed yes-instance `i` has a certificate that passes `check` and whose encoding has
length at most `32 * (|e(i)| + 1) ^ 3`, where `|e(i)|` is the length of the encoding of `i`. -/
private theorem complete (i : Inst) (h : WellFormed i ∧ CommonEmbeddedSubtreeFeasible i) :
    ∃ c : Cert, check (i, c) = true ∧
      (bitEncode c).length ≤ 32 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨⟨⟨v₁, v₂, r₁, r₂⟩, hK⟩, T, hT, hKT, e₁, e₂⟩ := h
  have hi₁ := PolyRaw.length_encode_fst_le i
  have hi₂ := (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  have hn₁ := (PolyRaw.length_le_encode_list i.1).trans hi₁
  have hn₂ := (PolyRaw.length_le_encode_list i.2.1).trans hi₂
  obtain ⟨f, hf, hl, -⟩ := id e₁
  have hn : T.n ≤ i.1.length := by
    have h := Fintype.card_le_of_injective f hf
    rwa [Fintype.card_fin, Fintype.card_fin] at h
  set X := (bitEncode i).length
  obtain ⟨S, hS, hL, hb⟩ := tree_complete hT (hn.trans hn₁)
  obtain ⟨b₁, h₁, hb₁⟩ := emb_complete v₁ r₁ hL e₁ hn₁
  obtain ⟨b₂, h₂, hb₂⟩ := emb_complete v₂ r₂ hL e₂ hn₂
  have hlen : (table T).length = T.n := List.length_ofFn
  have ht : (bitEncode (table T)).length ≤ X * (2 * (3 * X + 1) + 1) := by
    refine (PolyRaw.length_encode_list_le _ (3 * X + 1) fun p hp => ?_).trans
      (Nat.mul_le_mul_right _ (hlen ▸ hn.trans hn₁))
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hp
    have hc : (T.parent y).elim 0 (fun z => z.val + 1) ≤ X := by
      cases T.parent y with
      | none => exact Nat.zero_le _
      | some z => exact (Nat.succ_le_of_lt z.isLt).trans (hn.trans hn₁)
    have hc' := (size_le_self _).trans hc
    have hy : (bitEncode (T.label y)).length ≤ X := by
      rw [hl y]
      exact (PolyRaw.length_encode_snd_le _).trans
        ((PolyRaw.length_encode_mem_le (List.getElem_mem (f y).isLt)).trans hi₁)
    rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    dsimp only
    omega
  refine ⟨((table T, S), b₁, b₂), ?_, ?_⟩
  · simp only [check, hS, h₁, h₂, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hK, hlen ▸ hKT⟩
  · simp only [PolyRaw.length_encode_prod] at hb₁ hb₂ ⊢
    nlinarith [Nat.zero_le (X ^ 2)]

/-! ### Membership in NP -/

/-- The tail of a list computed by a raw polynomial-time map is raw polynomial-time. -/
private theorem tail_comp {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {l : α → List β}
    (hl : PolyRaw l) : PolyRaw fun a => (l a).tail := hl.comp .tail

attribute [local fun_prop] PolyRaw.le tail_comp

private theorem polyRaw_check : PolyRaw check := by
  delta check embOk treeOk
  fun_prop

/-- **COMMON EMBEDDED SUBTREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem commonEmbeddedSubtree_mem_NP :
    commonEmbeddedSubtreeDec ∈ Cslib.Complexity.NP := by
  -- A certificate gives the common tree as a table, and for it, `T₁` and `T₂` the climbing list of
  -- every node (the node, then its parent, and so on up to the root), with the images of the nodes
  -- of the common tree in `T₁` and `T₂`. A climbing list is checked against its parent's, so proper
  -- ancestors are read off the lists and never computed.
  have listsC := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have listsD := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have tableC := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have tableD := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have imagesC := polyCanonical_prod listsC (polyCanonical_list polyCanonical_nat)
  have imagesD := polyDecodable_prod listsD (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CommonEmbeddedSubtreeFeasible i)
    (polyCanonical_prod tableC (polyCanonical_prod tableC polyCanonical_nat))
    (polyDecodable_prod tableD (polyDecodable_prod tableD polyDecodable_nat))
    (polyCanonical_prod (polyCanonical_prod tableC listsC) (polyCanonical_prod imagesC imagesC))
    (polyDecodable_prod (polyDecodable_prod tableD listsD) (polyDecodable_prod imagesD imagesD))
    (fun x => ?_) polyRaw_check sound (.C 32 * (.X + 1) ^ 3)
    fun i hi => by simpa using complete i hi
  unfold commonEmbeddedSubtreeDec
  cases bitDecode (α := CommonEmbeddedSubtreeInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.CommonEmbeddedSubtree

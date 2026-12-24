/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CommonEmbeddedSubtreeDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Sort

/-!
# SAT reduces to COMMON EMBEDDED SUBTREE

Reduce from INDEPENDENT-SET. Below the root, put one branch per vertex. For edge `j`,
put a leaf labeled `j + 2` under each endpoint, reserving labels 0 and 1 for the root
and the branches. The second tree is a star asking for `k` branches and one copy of
each edge label. Its full size is the threshold. Since the images of its children must be
incomparable, each edge needs an endpoint outside the chosen `k` vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CommonEmbeddedSubtree

open UnorderedTreeEditDistance (ofList)
open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect

private abbrev Table := List (ℕ × ℕ)
private abbrev Node (t : Table) := Fin t.length

private def tree (n : ℕ) (l : Table) : Table :=
  (0, 0) :: (List.replicate n (1, 1) ++ l)

private def copies (es : Table) : Table :=
  es.zipIdx.flatMap fun p => [(p.1.1 + 2, p.2 + 2), (p.1.2 + 2, p.2 + 2)]

private def requests (m : ℕ) : Table :=
  (List.range m).map fun j => (1, j + 2)

private def build (n k : ℕ) (es : Table) : CommonEmbeddedSubtreeInstance :=
  let star := tree k (requests es.length)
  (tree n (copies es), star, star.length)

/-! ### Parent codes and ancestry in the two trees -/

variable {n k m : ℕ} {l es : Table}

private def Valid (n : ℕ) (l : Table) : Prop :=
  ∀ p ∈ l, 0 < p.1 ∧ p.1 ≤ n + 1 ∧ 2 ≤ p.2

private theorem atRoot {x : Node (tree n l)} (hx : x.val = 0) :
    (tree n l).get x = (0, 0) := by
  rcases x with ⟨i, hi⟩
  change i = 0 at hx
  subst i
  rfl

private theorem atBranch {x : Node (tree n l)} (hx : 0 < x.val) (hn : x.val ≤ n) :
    (tree n l).get x = (1, 1) := by
  rcases x with ⟨_ | i, hi⟩
  · exact (Nat.lt_irrefl _ hx).elim
  change i + 1 ≤ n at hn
  simp only [List.get_eq_getElem, tree, List.getElem_cons_succ]
  rw [List.getElem_append_left (by rw [List.length_replicate]; omega), List.getElem_replicate]

private theorem leaf_lt {x : Node (tree n l)} (hx : n < x.val) :
    x.val - 1 - n < l.length := by
  have hi := x.isLt
  simp only [tree, List.length_cons, List.length_append, List.length_replicate] at hi
  omega

private theorem atLeaf {x : Node (tree n l)} (hx : n < x.val) :
    (tree n l).get x = l[x.val - 1 - n]'(leaf_lt hx) := by
  rcases x with ⟨_ | i, hi⟩
  · exact (Nat.not_lt_zero n hx).elim
  change n < i + 1 at hx
  simp only [List.get_eq_getElem, tree, List.getElem_cons_succ, Nat.add_sub_cancel]
  rw [List.getElem_append_right (by rw [List.length_replicate]; omega)]
  simp

private theorem Valid.info (h : Valid n l) (x : Node (tree n l)) :
    let p := (tree n l).get x
    p.1 ≤ n + 1 ∧ (p.1 = 0 ↔ x.val = 0) ∧ (p.2 = 0 ↔ x.val = 0) ∧
      (p.2 = 1 ↔ 0 < x.val ∧ x.val ≤ n) ∧ (x.val ≤ n → p.1 ≤ 1) := by
  dsimp only
  by_cases hx : x.val = 0
  · rw [atRoot hx]; simp [hx]
  rcases le_or_gt x.val n with hn | hn
  · rw [atBranch (Nat.pos_of_ne_zero hx) hn]; simp [hx, hn, Nat.pos_of_ne_zero hx]
  rw [atLeaf hn]
  have := h _ (List.getElem_mem (leaf_lt hn))
  omega

private theorem parent_iff {t : Table} (y x : Node t) :
    (ofList t).parent y = some x ↔ (t.get y).1 = x.val + 1 := by
  simp only [ofList, List.get_eq_getElem, Fin.getElem_fin]
  split
  · simp; omega
  · split <;> simp [Fin.ext_iff] <;> omega

-- A non-root ancestor can only be the immediate parent.
private theorem Valid.ancestor (h : Valid n l) (x y : Node (tree n l)) :
    IsAncestor (ofList (tree n l)) x y ↔
      (x.val = 0 ∧ y.val ≠ 0) ∨ ((tree n l).get y).1 = x.val + 1 := by
  constructor
  · intro ha
    induction ha with
    | single hp => exact .inr ((parent_iff _ _).mp hp)
    | @tail z w _ hp ih =>
      have hw := (parent_iff z w).mp hp
      have hz := h.info z
      have hy := h.info y
      left
      omega
  · rintro (⟨hx, hy⟩ | hp)
    · have hi := h.info y
      have len : n + 1 ≤ (tree n l).length := by simp [tree]
      let z : Node (tree n l) := ⟨((tree n l).get y).1 - 1, by omega⟩
      have hz : ((tree n l).get y).1 = z.val + 1 := by dsimp only [z]; omega
      have step := (parent_iff y z).mpr hz
      by_cases he : z.val = 0
      · exact .single ((parent_iff _ _).mpr (by omega))
      · have hb := atBranch (Nat.pos_of_ne_zero he) (show z.val ≤ n by omega)
        exact .tail (.single step) ((parent_iff z x).mpr (by rw [hb, hx]))
    · exact .single ((parent_iff _ _).mpr hp)

private theorem Valid.wellFormed (h : Valid n l) :
    (∀ p ∈ tree n l, p.1 ≤ (tree n l).length) ∧ (ofList (tree n l)).IsTree := by
  have len : n + 1 ≤ (tree n l).length := by simp [tree]
  refine ⟨fun p hp => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    exact (h.info i).1.trans len
  · have ha := (h.ancestor x x).mp hx
    have hi := h.info x
    omega
  · refine ⟨⟨0, show 0 < (tree n l).length by omega⟩, rfl, fun x hx => Fin.ext ?_⟩
    change x.val = 0
    have hi := h.info x
    by_contra hn
    let y : Node (tree n l) := ⟨((tree n l).get x).1 - 1, by omega⟩
    have hp := (parent_iff x y).mpr (by dsimp only [y]; omega)
    rw [hx] at hp
    contradiction

private theorem valid_requests : Valid k (requests m) := by
  simp [Valid, requests]

private theorem star_ancestor (x y : Node (tree k (requests m))) :
    IsAncestor (ofList (tree k (requests m))) x y ↔ x.val = 0 ∧ y.val ≠ 0 := by
  rw [valid_requests.ancestor]
  have hi := valid_requests.info y
  have hp : ((tree k (requests m)).get y).1 ≤ 1 := by
    rcases le_or_gt y.val k with h | h
    · exact hi.2.2.2.2 h
    · rw [atLeaf h]; simp [requests]
  omega

private theorem full_size (t s : Table) (hs : (ofList s).IsTree) :
    CommonEmbeddedSubtreeFeasible (t, s, s.length) ↔ Embeds (ofList s) (ofList t) := by
  constructor
  · rintro ⟨u, -, hu, ⟨f, hf, lf, af⟩, ⟨g, hg, lg, ag⟩⟩
    have hc := Fintype.card_le_of_injective g hg
    have hb := (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg, hc.antisymm (by rw [Fintype.card_fin, Fintype.card_fin]; exact hu)⟩
    let e := Equiv.ofBijective g hb
    have he (x) : g (e.symm x) = x := e.apply_symm_apply x
    refine ⟨f ∘ e.symm, hf.comp e.symm.injective, fun x => ?_, fun x y => ?_⟩
    · simpa only [he, Function.comp_apply] using (lg (e.symm x)).symm.trans (lf (e.symm x))
    · simpa only [he, Function.comp_apply] using
        (ag (e.symm x) (e.symm y)).symm.trans (af (e.symm x) (e.symm y))
  · exact fun h => ⟨ofList s, hs, le_rfl, h, id, Function.injective_id, fun _ => rfl,
      fun _ _ => .rfl⟩

/-! ### Choosing incomparable images for the children of the star -/

private def branch (l : Table) (i : Fin n) : Node (tree n l) :=
  ⟨i.val + 1, by simp [tree]; omega⟩

private theorem branch_get (i : Fin n) : (tree n l).get (branch l i) = (1, 1) :=
  atBranch (Nat.succ_pos _) i.isLt

private theorem leaf_mem {x : Node (tree n l)} (hx : n < x.val) : (tree n l).get x ∈ l := by
  rw [atLeaf hx]
  exact List.getElem_mem _

private theorem hasNode {p : ℕ × ℕ} (n : ℕ) (hp : p ∈ l) :
    ∃ x : Node (tree n l), (tree n l).get x = p :=
  List.mem_iff_get.mp (List.mem_cons_of_mem _ (List.mem_append_right _ hp))

private theorem request_label {x : Node (tree k (requests m))} (hx : k < x.val) :
    ((tree k (requests m)).get x).2 = x.val - 1 - k + 2 := by
  rw [atLeaf hx]
  simp [requests]

-- Each edge occurrence has exactly its two possible parents, even if edges repeat.
private theorem copies_iff {e : ℕ × ℕ} {j p : ℕ} (hj : es[j]? = some e) :
    (p, j + 2) ∈ copies es ↔ p = e.1 + 2 ∨ p = e.2 + 2 := by
  constructor
  · intro hp
    obtain ⟨⟨a, i⟩, hi, ha⟩ := List.mem_flatMap.mp hp
    have hi : es[i]? = some a := List.mem_zipIdx_iff_getElem?.mp hi
    simp only [List.mem_cons, Prod.mk.injEq, Nat.add_right_cancel_iff, List.not_mem_nil,
      or_false] at ha
    have : j = i := ha.elim And.right And.right
    subst i
    obtain rfl := Option.some.inj (hj.symm.trans hi)
    exact ha.imp And.left And.left
  · intro hp
    refine List.mem_flatMap.mpr ⟨(e, j), List.mem_zipIdx_iff_getElem?.mpr hj, ?_⟩
    simpa using hp

private theorem valid_copies {bs : List Bool} : Valid n (copies (edgesOfBits n bs)) := by
  intro p hp
  obtain ⟨⟨e, j⟩, hj, he⟩ := List.mem_flatMap.mp hp
  have hj : (edgesOfBits n bs)[j]? = some e := List.mem_zipIdx_iff_getElem?.mp hj
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  have := edge_increasing (List.getElem_mem h)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> dsimp only <;> omega

private def Selection (n k : ℕ) (es : Table) : Prop :=
  ∃ g : Fin k → Fin n, Function.Injective g ∧
    ∀ e ∈ es, (∀ i, e.1 ≠ (g i).val) ∨ (∀ i, e.2 ≠ (g i).val)

private theorem selection_of_embeds (h : Valid n (copies es))
    (he : Embeds (ofList (tree k (requests es.length))) (ofList (tree n (copies es)))) :
    Selection n k es := by
  obtain ⟨f, hf, hl, ha⟩ := he
  let s := tree k (requests es.length)
  let t := tree n (copies es)
  change ∀ x : Node s, (s.get x).2 = (t.get (f x)).2 at hl
  have pick (i : Fin k) : ∃ v : Fin n, (f (branch (requests es.length) i)).val = v.val + 1 := by
    let x := branch (requests es.length) i
    have hi : (t.get (f x)).2 = 1 := (hl x).symm.trans (congrArg Prod.snd (branch_get i))
    obtain ⟨hp, hu⟩ := (h.info (f x)).2.2.2.1.mp hi
    exact ⟨⟨(f x).val - 1, by omega⟩, (Nat.sub_add_cancel hp).symm⟩
  choose g hg using pick
  refine ⟨g, fun i j hij => ?_, fun e he => ?_⟩
  · have hxy : branch (requests es.length) i = branch (requests es.length) j :=
      hf (Fin.ext (by rw [hg, hg, hij]))
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val hxy))
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨y, hy⟩ := hasNode k (show (1, j + 2) ∈ requests es.length from
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    have lab : (t.get (f y)).2 = j + 2 := (hl y).symm.trans (congrArg Prod.snd hy)
    have hi := h.info (f y)
    have hn : n < (f y).val := by dsimp only [t] at lab; omega
    have hm : ((t.get (f y)).1, j + 2) ∈ copies es := by
      rw [← lab]; exact leaf_mem hn
    have avoid (i : Fin k) : (t.get (f y)).1 ≠ (g i).val + 2 := by
      intro hp
      let x := branch (requests es.length) i
      have ha' := (ha x y).mpr ((h.ancestor (f x) (f y)).mpr
        (.inr (by rw [show (f x).val = _ from hg i]; exact hp)))
      exact Nat.succ_ne_zero _ ((star_ancestor x y).mp ha').1
    rcases (copies_iff (List.getElem?_eq_getElem hj)).mp hm with hp | hp
    · exact .inl fun i hi => avoid i (hp.trans (by rw [hi]))
    · exact .inr fun i hi => avoid i (hp.trans (by rw [hi]))

private theorem embeds_of_selection (h : Valid n (copies es)) (hs : Selection n k es) :
    Embeds (ofList (tree k (requests es.length))) (ofList (tree n (copies es))) := by
  obtain ⟨g, hg, avoid⟩ := hs
  let s := tree k (requests es.length)
  let t := tree n (copies es)
  -- Match the branch children by `g`. No image may have a selected branch as its parent.
  have pick (x : Node s) : ∃ y : Node t, (s.get x).2 = (t.get y).2 ∧
      ((s.get x).2 = 1 → ∃ i, x.val = i.val + 1 ∧ y.val = (g i).val + 1) ∧
      ∀ i, (t.get y).1 ≠ (g i).val + 2 := by
    by_cases hx : x.val = 0
    · refine ⟨⟨0, by simp [t, tree]⟩, ?_⟩
      dsimp only [s, t]
      rw [atRoot hx, atRoot rfl]
      simp
    rcases le_or_gt x.val k with hk | hk
    · let i : Fin k := ⟨x.val - 1, by omega⟩
      refine ⟨branch (copies es) (g i), ?_⟩
      dsimp only [s, t]
      rw [atBranch (Nat.pos_of_ne_zero hx) hk, branch_get]
      exact ⟨rfl, fun _ => ⟨i, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hx)).symm, rfl⟩,
        fun _ => by dsimp; omega⟩
    · let j := x.val - 1 - k
      have hj : j < es.length := by simpa [requests] using leaf_lt hk
      have ex : ∃ p, (p, j + 2) ∈ copies es ∧ ∀ i, p ≠ (g i).val + 2 := by
        rcases avoid es[j] (List.getElem_mem hj) with ha | ha
        · exact ⟨_, (copies_iff (List.getElem?_eq_getElem hj)).mpr (.inl rfl),
            fun i he => ha i (Nat.add_right_cancel he)⟩
        · exact ⟨_, (copies_iff (List.getElem?_eq_getElem hj)).mpr (.inr rfl),
            fun i he => ha i (Nat.add_right_cancel he)⟩
      obtain ⟨p, hp, hu⟩ := ex
      obtain ⟨y, hy⟩ := hasNode n hp
      refine ⟨y, ?_⟩
      dsimp only [s, t]
      rw [request_label hk, hy]
      exact ⟨rfl, fun h1 => by omega, hu⟩
  choose f lf bf pf using pick
  have root (x : Node s) : (f x).val = 0 ↔ x.val = 0 := by
    rw [← (h.info (f x)).2.2.1, ← lf, (valid_requests.info x).2.2.1]
  refine ⟨f, fun (x y : Node s) hxy => ?_, lf, fun (x y : Node s) => ?_⟩
  · have he : (s.get x).2 = (s.get y).2 := by rw [lf, lf, hxy]
    have ix := valid_requests.info x
    have iy := valid_requests.info y
    by_cases hb : (s.get x).2 = 1
    · obtain ⟨i, hi, fi⟩ := bf x hb
      obtain ⟨j, hj, fj⟩ := bf y (he.symm.trans hb)
      rw [hxy] at fi
      have := hg (Fin.ext (Nat.succ.inj (fi.symm.trans fj)))
      exact Fin.ext (by rw [hi, hj, this])
    dsimp only [s] at hb he
    by_cases hx : x.val = 0
    · exact Fin.ext (by omega)
    have hx' : k < x.val := by omega
    have hy' : k < y.val := by omega
    rw [request_label hx', request_label hy'] at he
    exact Fin.ext (by omega)
  · simp only [star_ancestor x y, h.ancestor (f x) (f y), ne_eq, root]
    refine (or_iff_left_of_imp ?_).symm
    intro hp
    have ix := h.info (f x)
    have iy := h.info (f y)
    by_cases hx : (f x).val = 0
    · exact ⟨(root x).mp hx, fun hy => by have := (root y).mpr hy; omega⟩
    have hb : (s.get x).2 = 1 := (lf x).trans (ix.2.2.2.1.mpr (by omega))
    obtain ⟨i, -, hi⟩ := bf x hb
    exact (pf y i (by rw [hp, hi])).elim

/-! ### Agreement with INDEPENDENT-SET -/

private theorem selection_iff {bs : List Bool} (hb : bs.length = (pairs n).length) :
    Selection n k (edgesOfBits n bs) ↔ ∃ s, (toGraph n bs).IsNIndepSet k s := by
  constructor
  · rintro ⟨g, hg, avoid⟩
    refine ⟨Finset.univ.image g, ?_, by rw [Finset.card_image_of_injective _ hg]; simp⟩
    have ordered (i j : Fin k) (hij : g i < g j) (ha : (toGraph n bs).Adj (g i) (g j)) :
        False := by
      have hm := (mem_edges hb (show (g i).val < (g j).val from hij) (g j).isLt).mpr ha.2
      exact (avoid _ hm).elim (fun h => h i rfl) (fun h => h j rfl)
    intro x hx y hy hne ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact (lt_or_gt_of_ne hne).elim (fun h => ordered i j h ha) (fun h => ordered j i h ha.symm)
  · rintro ⟨s, hs⟩
    let g := s.orderEmbOfFin hs.card_eq
    refine ⟨g, g.injective, ?_⟩
    rintro ⟨u, v⟩ he
    obtain ⟨huv, hv⟩ := edge_increasing he
    by_contra! h
    obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := h
    have hne : g i ≠ g j := fun heq => huv.ne (congrArg Fin.val heq)
    exact hs.isIndepSet (s.orderEmbOfFin_mem hs.card_eq i) (s.orderEmbOfFin_mem hs.card_eq j)
      hne ⟨hne, (mem_edges hb huv hv).mp he⟩

private theorem agreement (k : ℕ) {bs : List Bool} (hb : bs.length = (pairs n).length) :
    indSetDec (encodeKG k n bs) =
      commonEmbeddedSubtreeDec (bitEncode (build n k (edgesOfBits n bs))) := by
  let l := copies (edgesOfBits n bs)
  let r := requests (edgesOfBits n bs).length
  have h : Valid n l := valid_copies
  have a := h.wellFormed
  have b := (valid_requests (k := k) (m := (edgesOfBits n bs).length)).wellFormed
  have hw : WellFormed (build n k (edgesOfBits n bs)) :=
    ⟨⟨a.1, b.1, a.2, b.2⟩, Nat.succ_pos _⟩
  rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true, and_iff_right hb, ← selection_iff hb]
  simp only [commonEmbeddedSubtreeDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  rw [build, full_size (tree n l) (tree k r) b.2]
  exact ⟨embeds_of_selection h, selection_of_embeds h⟩

/-! ### Computing the reduction on bit strings -/

-- Keep the unary graph encoding as a length bound. The parser returns the vertex count and
-- target size in binary, so a range of either unbounded field would not be polynomial-time.
private abbrev Input := List Bool × ℕ × Table × ℕ × ℕ

private def convert (p : Input) :=
  build (min p.2.1 p.1.length) (min p.2.2.2.1 p.1.length) p.2.2.1

private theorem poly_tree {f : Input → ℕ} {g : Input → Table} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun p => tree (min (f p) p.1.length) (g p)) := by
  have len : PolyRaw (fun p : Input => p.1.length) := PolyRaw.fst.comp .length
  have size : PolyRaw (fun p => min (f p) p.1.length) :=
    (hf.natSub (hf.natSub len)).congr fun p => by omega
  have hr := size.range Polynomial.X fun p => by
    have := PolyRaw.length_le_encode_list p.1
    rw [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  have rep := PolyRaw.listMap (f := fun (_ : Input) (_ : ℕ) => ((1, 1) : ℕ × ℕ)) hr
    (PolyRaw.const _)
  exact (PolyRaw.cons (PolyRaw.const (0, 0)) (rep.append hg)).congr fun p => by
    simp only [List.map_const', List.length_range, tree]

private theorem poly_convert : PolyRaw convert := by
  have es : PolyRaw (fun p : Input => p.2.2.1) := PolyRaw.snd.comp .snd_fst
  have hc : PolyRaw (fun p : Input => copies p.2.2.1) := by
    have i : PolyRaw (fun p : Input × ((ℕ × ℕ) × ℕ) => p.2.2 + 2) :=
      PolyRaw.snd_snd.natAdd (PolyRaw.const 2)
    have e : PolyRaw (fun p : Input × ((ℕ × ℕ) × ℕ) => p.2.1) := PolyRaw.snd_fst
    exact PolyRaw.listFlatMapIdx (h := fun p : Input => p.2.2.1)
      (f := fun _ p => [(p.1.1 + 2, p.2 + 2), (p.1.2 + 2, p.2 + 2)]) es
      ((((e.comp .fst).natAdd (.const 2)).pair i).cons
        (((e.comp .snd).natAdd (.const 2)).pair i).singleton)
  have hr : PolyRaw (fun p : Input => requests p.2.2.1.length) :=
    PolyRaw.listMap (f := fun (_ : Input) j => (1, j + 2)) (es.comp .rangeLength)
      ((PolyRaw.const 1).pair (PolyRaw.snd.natAdd (.const 2)))
  have hk : PolyRaw (fun p : Input => p.2.2.2.1) := PolyRaw.snd_snd.comp .snd_fst
  have star := poly_tree hk hr
  exact (poly_tree PolyRaw.snd_fst hc).pair (star.pair (star.comp .length))

private def prepare (x : List Bool) := delimit (bitEncode x) ++ cliqueToDensest x

private theorem prepare_eq (k : ℕ) {bs : List Bool} (hb : bs.length = (pairs n).length) :
    prepare (encodeKG k n bs) =
      bitEncode (encodeKG k n bs, n, edgesOfBits n bs, k, k.choose 2) := by
  simp only [prepare, cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte, PolyRaw.encode_pair]

/-- **SAT reduces to COMMON EMBEDDED SUBTREE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MAXIMUM COMMON EMBEDDED SUB-TREE; Zhang
and Jiang (1994); Kilpeläinen and Mannila (1995). -/
public theorem satDec_polyManyOneRed_commonEmbeddedSubtree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec commonEmbeddedSubtreeDec := by
  obtain ⟨f, hf, he⟩ := poly_convert
  have hp : IsPolyTime prepare := FrameLoop.polyPack
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
    CliqueReduction.isPolyTime_cliqueToDensest
  have correct (k n : ℕ) (bs : List Bool) (hb : bs.length = (pairs n).length) :
      indSetDec (encodeKG k n bs) = commonEmbeddedSubtreeDec (f (prepare (encodeKG k n bs))) := by
    rw [prepare_eq k hb, he, convert, min_eq_left (by simp [encodeKG]; omega),
      min_eq_left (by simp [encodeKG])]
    exact agreement k hb
  refine ⟨f ∘ prepare ∘ flipKG ∘ reduceClique,
    isPolyTime_reduceClique.comp (isPolyTime_flipKG.comp (hp.comp hf)), fun x => ?_⟩
  simp only [Function.comp_apply, satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG]
  -- Even a decoding failure gives a valid graph encoding: `noKG` asks for one of zero vertices.
  unfold reduceClique
  split <;> simp only [toClique, noKG, flipKG, decodeKG_encodeKG] <;> apply correct
  · simp [cliqueBits]
  · rfl

end MetaMathlibExt.Complexity.NPComplete.CommonEmbeddedSubtree

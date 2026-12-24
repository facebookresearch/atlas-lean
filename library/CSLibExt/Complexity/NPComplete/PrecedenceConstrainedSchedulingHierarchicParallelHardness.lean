/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallelDefs
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to PRECEDENCE CONSTRAINED SCHEDULING for hierarchic parallel graphs

`satDec_polyManyOneRed_precedenceConstrainedSchedulingHierarchicParallel`: a polynomial-time
many-one reduction from SAT (`Cslib.CookLevin.satDec`) to PRECEDENCE CONSTRAINED SCHEDULING
restricted to precedence orders whose Hasse diagram is a hierarchic parallel graph
(`precedenceConstrainedSchedulingHierarchicParallelDec`: unit-length tasks, `m` processors, a
deadline `D`, with `m` part of the instance).

Source:
E. W. Mayr, "Well structured parallel programs are not easier to schedule", Report
STAN-CS-81-880, Department of Computer Science, Stanford University (1981), Theorem 1;
D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 4 (1983), 189-203,
doi:10.1016/0196-6774(83)90045-7, PRECEDENCE CONSTRAINED SCHEDULING [SS9];
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS9] PRECEDENCE CONSTRAINED
SCHEDULING.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallel

open PrecedenceConstrainedScheduling (Task Prec taskLength running
  PrecedenceConstrainedSchedulingInstance PrecedenceConstrainedSchedulingFeasible)

/-! ### Level chains -/

-- The middle parts of a diamond: `k + 1` single nodes.
private def nodes : ℕ → Branches
  | 0 => .one .node
  | k + 1 => .cons .node (nodes k)

private theorem size_nodes : ∀ k : ℕ, (nodes k).size = k + 1
  | 0 => by simp [nodes, Branches.size, HPG.size]
  | k + 1 => by
    simp only [nodes, Branches.size, HPG.size, size_nodes k]
    omega

private theorem before_nodes : ∀ k x y : ℕ, (nodes k).before x y = false
  | 0, _, _ => by simp [nodes, Branches.before, HPG.before]
  | k + 1, x, y => by
    simp [nodes, Branches.before, HPG.before, before_nodes k]

-- A chain of levels; the `j`-th entry is the number of nodes of level `j`.
private def wchain : List ℕ → HPG
  | [] => .node
  | [_] => .node
  | _ :: w :: rest =>
    if 2 ≤ w then .diamond .node (nodes (w - 1)) (wchain rest)
    else .series .node (wchain (w :: rest))

-- The level of each node of a chain, in the numbering of `wchain`.
private def lvls (ws : List ℕ) : List ℕ := ws.zipIdx.flatMap fun p => List.replicate p.1 p.2

private theorem lvls_cons (w : ℕ) (ws : List ℕ) :
    lvls (w :: ws) = List.replicate w 0 ++ (lvls ws).map (· + 1) := by
  simp only [lvls, List.zipIdx_cons, List.flatMap_cons, List.map_flatMap, List.map_replicate]
  rw [List.zipIdx_succ, List.flatMap_map]

private theorem length_lvls : ∀ ws : List ℕ, (lvls ws).length = ws.sum
  | [] => rfl
  | w :: ws => by
    rw [lvls_cons, List.length_append, List.length_replicate, List.length_map, length_lvls ws,
      List.sum_cons]

-- Every level has a node, the first and last levels have one node, and of two adjacent levels at
-- least one has a single node.
private def Good (ws : List ℕ) : Prop :=
  ws.head? = some 1 ∧ ws.getLast? = some 1 ∧ (∀ w ∈ ws, 1 ≤ w) ∧
    ∀ k, k + 1 < ws.length → ws.getD k 0 = 1 ∨ ws.getD (k + 1) 0 = 1

private theorem good_head {w : ℕ} {ws : List ℕ} (h : Good (w :: ws)) : w = 1 := by
  simpa using h.1

private theorem good_series {w v : ℕ} {rest : List ℕ} (h : Good (w :: v :: rest)) (hv : v < 2) :
    Good (v :: rest) := by
  obtain ⟨-, h2, h3, h4⟩ := h
  have hv1 : 1 ≤ v := h3 v (by simp)
  refine ⟨by simp; omega, ?_, fun u hu => h3 u (List.mem_cons_of_mem _ hu), fun k hk => ?_⟩
  · rwa [List.getLast?_cons_cons] at h2
  · exact h4 (k + 1) (by simp at hk ⊢; omega)

private theorem good_diamond {w v : ℕ} {rest : List ℕ} (h : Good (w :: v :: rest)) (hv : 2 ≤ v) :
    Good rest := by
  obtain ⟨-, h2, h3, h4⟩ := h
  cases rest with
  | nil => simp at h2; omega
  | cons r rest =>
    have h5 := h4 1 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h5
    refine ⟨by simp; omega, ?_, fun u hu => h3 u (by simp [hu]), fun k hk => ?_⟩
    · rwa [List.getLast?_cons_cons, List.getLast?_cons_cons] at h2
    · have := h4 (k + 2) (by simp at hk ⊢; omega)
      simpa using this

private theorem getD_lvls_cons (w : ℕ) (ws : List ℕ) (x : ℕ) (hx : x < (lvls (w :: ws)).length) :
    (lvls (w :: ws)).getD x 0 = if x < w then 0 else (lvls ws).getD (x - w) 0 + 1 := by
  rw [lvls_cons] at hx ⊢
  simp only [List.length_append, List.length_replicate, List.length_map] at hx
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate, List.getElem?_map]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp

private theorem wchain_spec : ∀ ws : List ℕ, Good ws →
    (wchain ws).size = (lvls ws).length ∧ ∀ x y, (wchain ws).before x y = true ↔
      x < (lvls ws).length ∧ y < (lvls ws).length ∧ (lvls ws).getD x 0 < (lvls ws).getD y 0
  | [], h => absurd h.1 (by simp)
  | [w], h => by
    obtain rfl := good_head h
    refine ⟨by simp [wchain, HPG.size, lvls], fun x y => ?_⟩
    simp only [wchain, HPG.before, Bool.false_eq_true, false_iff, not_and, not_lt]
    intro hx hy
    simp [lvls] at hx hy ⊢
  | w :: v :: rest, h => by
    obtain rfl := good_head h
    by_cases hv : 2 ≤ v
    · obtain ⟨ih1, ih2⟩ := wchain_spec rest (good_diamond h hv)
      have hlen : (lvls (1 :: v :: rest)).length = 1 + v + (lvls rest).length := by
        simp only [length_lvls, List.sum_cons]
        omega
      refine ⟨?_, fun x y => ?_⟩
      · simp only [wchain, hv, ↓reduceIte, HPG.size, size_nodes, ih1, hlen]
        omega
      · simp only [wchain, hv, ↓reduceIte, HPG.before, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        simp only [HPG.size, size_nodes, before_nodes, ih1, ih2, Bool.false_eq_true, and_false,
          false_or]
        have hv' : v - 1 + 1 = v := by omega
        have lv (z : ℕ) (hz : z < 1 + v + (lvls rest).length) : (lvls (1 :: v :: rest)).getD z 0 =
            if z = 0 then 0 else if z ≤ v then 1 else (lvls rest).getD (z - (1 + v)) 0 + 2 := by
          have e1 : (lvls (v :: rest)).length = v + (lvls rest).length := by
            simp only [length_lvls, List.sum_cons]
          rw [getD_lvls_cons _ _ _ (by omega)]
          split_ifs with h1 h2 h3 h3 <;> try omega
          · rw [getD_lvls_cons _ _ _ (by omega)]
            simp only [show z - 1 < v by omega, ↓reduceIte]
          · rw [getD_lvls_cons _ _ _ (by omega)]
            simp only [show ¬z - 1 < v by omega, ↓reduceIte, Nat.sub_sub]
        rw [hlen, hv']
        by_cases hx : x < 1 + v + (lvls rest).length
        · by_cases hy : y < 1 + v + (lvls rest).length
          · rw [lv x hx, lv y hy]
            split_ifs <;> constructor <;> intro hh <;> omega
          · constructor
            · rintro ((⟨⟨-, -⟩, -, h, -⟩ | ⟨-, h⟩) | ⟨-, h⟩) <;> omega
            · rintro ⟨-, h, -⟩; omega
        · constructor
          · rintro ((⟨⟨-, -⟩, h, -⟩ | ⟨⟨h, -⟩, -⟩) | ⟨⟨⟨-, h⟩, -⟩, -⟩) <;> omega
          · rintro ⟨h, -⟩; omega
    · have hv1 : v = 1 := by have := h.2.2.1 v (by simp); omega
      subst hv1
      obtain ⟨ih1, ih2⟩ := wchain_spec (1 :: rest) (good_series h (by omega))
      have hlen : (lvls (1 :: 1 :: rest)).length = 1 + (lvls (1 :: rest)).length := by
        simp only [length_lvls, List.sum_cons]
      refine ⟨?_, fun x y => ?_⟩
      · simp only [wchain, hv, ↓reduceIte, HPG.size, ih1, hlen]
      · simp only [wchain, hv, ↓reduceIte, HPG.before, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        simp only [HPG.size, ih1, ih2, Bool.false_eq_true, and_false, false_or]
        rw [hlen]
        by_cases hx : x < 1 + (lvls (1 :: rest)).length
        · by_cases hy : y < 1 + (lvls (1 :: rest)).length
          · rw [getD_lvls_cons 1 (1 :: rest) x (by omega),
              getD_lvls_cons 1 (1 :: rest) y (by omega)]
            split_ifs <;> constructor <;> intro hh <;> omega
          · constructor
            · rintro (⟨-, -, h, -⟩ | ⟨-, h⟩) <;> omega
            · rintro ⟨-, h, -⟩; omega
        · constructor
          · rintro (⟨⟨-, -⟩, h, -⟩ | ⟨⟨h, -⟩, -⟩) <;> omega
          · rintro ⟨h, -⟩; omega

/-! ### Labelled hierarchic parallel graphs -/

private abbrev Lab := ℕ × ℕ × ℕ

private abbrev d0 : Lab := (0, 0, 0)

-- `t` numbers its nodes as `L` lists their labels, and orders them as `R` orders the labels.
private def HLab (R : Lab → Lab → Bool) (t : HPG) (L : List Lab) : Prop :=
  t.size = L.length ∧ ∀ x y, t.before x y = true ↔
    x < L.length ∧ y < L.length ∧ R (L.getD x d0) (L.getD y d0) = true

private def BLab (R : Lab → Lab → Bool) (bs : Branches) (L : List Lab) : Prop :=
  bs.size = L.length ∧ ∀ x y, bs.before x y = true ↔
    x < L.length ∧ y < L.length ∧ R (L.getD x d0) (L.getD y d0) = true

-- The middle parts of a diamond, from a list of graphs and a last graph.
private def brs : List HPG → HPG → Branches
  | [], h => .one h
  | g :: gs, h => .cons g (brs gs h)

-- No label of `L` is related to a label of `L'`, in either direction.
private def Apart (R : Lab → Lab → Bool) (L L' : List Lab) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L', R a b = false ∧ R b a = false

private theorem getD_append_lt {L M : List Lab} {x : ℕ} (h : x < L.length) :
    (L ++ M).getD x d0 = L.getD x d0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_ge {L M : List Lab} {x : ℕ} (h : L.length ≤ x) :
    (L ++ M).getD x d0 = M.getD (x - L.length) d0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private theorem getD_mem {L : List Lab} {x : ℕ} (h : x < L.length) : L.getD x d0 ∈ L := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

private theorem brs_spec (R : Lab → Lab → Bool) :
    ∀ (gs : List (HPG × List Lab)) (h : HPG) (Lh : List Lab), (∀ p ∈ gs, HLab R p.1 p.2) →
      HLab R h Lh → (gs.map Prod.snd ++ [Lh]).Pairwise (Apart R) →
      BLab R (brs (gs.map Prod.fst) h) ((gs.map Prod.snd).flatten ++ Lh)
  | [], h, Lh, _, hh, _ => by
    simpa [brs, BLab, HLab, Branches.size, Branches.before] using hh
  | (g, Lg) :: gs, h, Lh, hgs, hh, hp => by
    rw [List.map_cons, List.cons_append, List.pairwise_cons] at hp
    obtain ⟨ih1, ih2⟩ := brs_spec R gs h Lh (fun p hp' => hgs p (List.mem_cons_of_mem _ hp')) hh
      hp.2
    obtain ⟨hg1, hg2⟩ := hgs (g, Lg) (by simp)
    dsimp only at hg1 hg2
    have hap : ∀ a ∈ Lg, ∀ b ∈ (gs.map Prod.snd).flatten ++ Lh, R a b = false ∧ R b a = false := by
      intro a ha b hb
      rw [List.mem_append, List.mem_flatten] at hb
      rcases hb with ⟨L', hL', hb⟩ | hb
      · exact hp.1 L' (List.mem_append_left _ hL') a ha b hb
      · exact hp.1 Lh (by simp) a ha b hb
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    generalize (gs.map Prod.snd).flatten ++ Lh = M at ih1 ih2 hap ⊢
    refine ⟨?_, fun x y => ?_⟩
    · simp only [brs, Branches.size, hg1, ih1, List.length_append]
    · simp only [brs, Branches.before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rw [hg1, hg2, ih2, List.length_append]
      by_cases hx : x < Lg.length <;> by_cases hy : y < Lg.length
      · rw [getD_append_lt (M := M) hx, getD_append_lt (M := M) hy]
        constructor
        · rintro (⟨⟨-, -⟩, h⟩ | ⟨⟨h, -⟩, -⟩)
          · exact ⟨by omega, by omega, h.2.2⟩
          · omega
        · rintro ⟨-, -, h⟩
          exact Or.inl ⟨⟨hx, hy⟩, hx, hy, h⟩
      · rw [getD_append_lt (M := M) hx, getD_append_ge (L := Lg) (M := M) (x := y) (by omega)]
        constructor
        · rintro (⟨⟨-, h⟩, -⟩ | ⟨⟨h, -⟩, -⟩) <;> omega
        · rintro ⟨-, hy', h⟩
          rw [(hap _ (getD_mem hx) _ (getD_mem (by omega))).1] at h
          exact absurd h (by simp)
      · rw [getD_append_ge (L := Lg) (M := M) (x := x) (by omega), getD_append_lt (M := M) hy]
        constructor
        · rintro (⟨⟨h, -⟩, -⟩ | ⟨⟨-, h⟩, -⟩) <;> omega
        · rintro ⟨hx', -, h⟩
          rw [(hap _ (getD_mem hy) _ (getD_mem (by omega))).2] at h
          exact absurd h (by simp)
      · rw [getD_append_ge (L := Lg) (M := M) (x := x) (by omega),
          getD_append_ge (L := Lg) (M := M) (x := y) (by omega)]
        constructor
        · rintro (⟨⟨h, -⟩, -⟩ | ⟨-, h1, h2, h⟩)
          · omega
          · exact ⟨by omega, by omega, h⟩
        · rintro ⟨h1, h2, h⟩
          exact Or.inr ⟨⟨by omega, by omega⟩, by omega, by omega, h⟩

private theorem getD_wrap_zero (top bot : Lab) (L : List Lab) :
    (top :: (L ++ [bot])).getD 0 d0 = top := rfl

private theorem getD_wrap_mid (top bot : Lab) (L : List Lab) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x ≤ L.length) : (top :: (L ++ [bot])).getD x d0 = L.getD (x - 1) d0 := by
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
  rw [List.getD_cons_succ, getD_append_lt (by omega), Nat.add_sub_cancel]

private theorem getD_wrap_bot (top bot : Lab) (L : List Lab) :
    (top :: (L ++ [bot])).getD (L.length + 1) d0 = bot := by
  rw [List.getD_cons_succ, getD_append_ge le_rfl, Nat.sub_self]
  rfl

private theorem diamond_spec (R : Lab → Lab → Bool) (bs : Branches) (L : List Lab)
    (top bot : Lab) (hb : BLab R bs L) (h1 : R top top = false) (h2 : R bot bot = false)
    (h3 : R top bot = true) (h4 : R bot top = false)
    (h5 : ∀ a ∈ L, R top a = true ∧ R a bot = true ∧ R a top = false ∧ R bot a = false) :
    HLab R (.diamond .node bs .node) (top :: (L ++ [bot])) := by
  obtain ⟨hs, hbe⟩ := hb
  refine ⟨by simp [HPG.size, hs]; omega, fun x y => ?_⟩
  simp only [HPG.before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  simp only [HPG.size, hs, hbe, Bool.false_eq_true, and_false, false_or, or_false,
    List.length_cons, List.length_append, List.length_nil, zero_add]
  have mem (z : ℕ) (h1 : 1 ≤ z) (h2 : z ≤ L.length) : L.getD (z - 1) d0 ∈ L := getD_mem (by omega)
  have big (z : ℕ) (hz : L.length + 2 ≤ z) (w : ℕ) (P : Prop) :
      ((1 ≤ z ∧ 1 ≤ w) ∧ z - 1 < L.length ∧ w - 1 < L.length ∧ P ∨
        (z < 1 ∧ 1 ≤ w) ∧ w < 1 + L.length + 1) ∨
        ((1 ≤ z ∧ z < 1 + L.length) ∧ 1 + L.length ≤ w) ∧ w < 1 + L.length + 1 ↔ False := by
    constructor
    · rintro ((⟨⟨-, -⟩, h, -⟩ | ⟨⟨h, -⟩, -⟩) | ⟨⟨⟨-, h⟩, -⟩, -⟩) <;> omega
    · exact False.elim
  rcases (show x = 0 ∨ (1 ≤ x ∧ x ≤ L.length) ∨ x = L.length + 1 ∨ L.length + 2 ≤ x by omega)
    with rfl | hx | rfl | hx
  · rw [getD_wrap_zero]
    rcases (show y = 0 ∨ (1 ≤ y ∧ y ≤ L.length) ∨ y = L.length + 1 ∨ L.length + 2 ≤ y by omega)
      with rfl | hy | rfl | hy
    · simp [h1]
    · rw [getD_wrap_mid _ _ _ hy.1 hy.2, (h5 _ (mem y hy.1 hy.2)).1]
      constructor
      · rintro ((⟨⟨h, -⟩, -⟩ | ⟨⟨-, -⟩, -⟩) | ⟨⟨⟨h, -⟩, -⟩, -⟩) <;>
          first | omega | exact ⟨by omega, by omega, rfl⟩
      · rintro -
        exact Or.inl (Or.inr ⟨⟨by omega, hy.1⟩, by omega⟩)
    · rw [getD_wrap_bot, h3]
      constructor
      · rintro -
        exact ⟨by omega, by omega, rfl⟩
      · rintro -
        exact Or.inl (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)
    · constructor
      · rintro ((⟨⟨h, -⟩, -⟩ | ⟨⟨-, -⟩, h⟩) | ⟨⟨⟨h, -⟩, -⟩, -⟩) <;> omega
      · rintro ⟨-, h, -⟩
        omega
  · rw [getD_wrap_mid _ _ _ hx.1 hx.2]
    have ha := h5 _ (mem x hx.1 hx.2)
    rcases (show y = 0 ∨ (1 ≤ y ∧ y ≤ L.length) ∨ y = L.length + 1 ∨ L.length + 2 ≤ y by omega)
      with rfl | hy | rfl | hy
    · rw [getD_wrap_zero, ha.2.2.1]
      constructor
      · rintro ((⟨⟨-, h⟩, -⟩ | ⟨⟨h, -⟩, -⟩) | ⟨⟨-, h⟩, -⟩) <;> omega
      · rintro ⟨-, -, h⟩
        exact absurd h (by simp)
    · rw [getD_wrap_mid _ _ _ hy.1 hy.2]
      constructor
      · rintro ((⟨-, -, -, h⟩ | ⟨⟨h, -⟩, -⟩) | ⟨⟨-, h⟩, -⟩)
        · exact ⟨by omega, by omega, h⟩
        · omega
        · omega
      · rintro ⟨-, -, h⟩
        exact Or.inl (Or.inl ⟨⟨hx.1, hy.1⟩, by omega, by omega, h⟩)
    · rw [getD_wrap_bot, ha.2.1]
      constructor
      · rintro -
        exact ⟨by omega, by omega, rfl⟩
      · rintro -
        exact Or.inr ⟨⟨⟨hx.1, by omega⟩, by omega⟩, by omega⟩
    · constructor
      · rintro ((⟨-, -, h, -⟩ | ⟨⟨h, -⟩, -⟩) | ⟨-, h⟩) <;> omega
      · rintro ⟨-, h, -⟩
        omega
  · rw [getD_wrap_bot]
    rcases (show y = 0 ∨ (1 ≤ y ∧ y ≤ L.length) ∨ y = L.length + 1 ∨ L.length + 2 ≤ y by omega)
      with rfl | hy | rfl | hy
    · rw [getD_wrap_zero, h4]
      simp
    · rw [getD_wrap_mid _ _ _ hy.1 hy.2, (h5 _ (mem y hy.1 hy.2)).2.2.2]
      constructor
      · rintro ((⟨-, h, -⟩ | ⟨⟨h, -⟩, -⟩) | ⟨⟨⟨-, h⟩, -⟩, -⟩) <;> omega
      · rintro ⟨-, -, h⟩
        exact absurd h (by simp)
    · rw [getD_wrap_bot, h2]
      constructor
      · rintro ((⟨-, h, -⟩ | ⟨⟨h, -⟩, -⟩) | ⟨⟨⟨-, h⟩, -⟩, -⟩) <;> omega
      · rintro ⟨-, -, h⟩
        exact absurd h (by simp)
    · constructor
      · rintro ((⟨-, h, -⟩ | ⟨⟨h, -⟩, -⟩) | ⟨⟨⟨-, h⟩, -⟩, -⟩) <;> omega
      · rintro ⟨-, h, -⟩
        omega
  · rw [big x hx]
    simp only [false_iff, not_and]
    intro h
    omega

private theorem lvls_range (w : ℕ → ℕ) : ∀ K : ℕ,
    lvls ((List.range K).map w) = (List.range K).flatMap fun j => List.replicate (w j) j
  | 0 => rfl
  | K + 1 => by
    rw [List.range_succ, List.map_append, List.flatMap_append, ← lvls_range w K]
    simp only [lvls, List.zipIdx_append, List.flatMap_append, List.length_map, List.length_range,
      List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    congr 1
    simp

private theorem getD_map_lt {L : List ℕ} {x : ℕ} (f : ℕ → Lab) (h : x < L.length) :
    (L.map f).getD x d0 = f (L.getD x 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map,
    List.getD_eq_getElem _ _ h]

private theorem chain_hlab (R : Lab → Lab → Bool) (tag : ℕ → Lab)
    (htag : ∀ j j', R (tag j) (tag j') = decide (j < j')) (ws : List ℕ) (hw : Good ws) :
    HLab R (wchain ws) ((lvls ws).map tag) := by
  obtain ⟨h1, h2⟩ := wchain_spec ws hw
  refine ⟨by rw [h1, List.length_map], fun x y => ?_⟩
  rw [h2, List.length_map]
  constructor
  · rintro ⟨hx, hy, h⟩
    exact ⟨hx, hy, by rw [getD_map_lt _ hx, getD_map_lt _ hy, htag]; exact decide_eq_true h⟩
  · rintro ⟨hx, hy, h⟩
    rw [getD_map_lt _ hx, getD_map_lt _ hy, htag] at h
    exact ⟨hx, hy, of_decide_eq_true h⟩

private theorem good_range (w : ℕ → ℕ) (K : ℕ) (hK : 0 < K) (h0 : w 0 = 1) (hl : w (K - 1) = 1)
    (hpos : ∀ j, 1 ≤ w j) (hadj : ∀ j, w j = 1 ∨ w (j + 1) = 1) :
    Good ((List.range K).map w) := by
  refine ⟨?_, ?_, ?_, fun k hk => ?_⟩
  · obtain ⟨K, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    simp [List.range_succ_eq_map, h0]
  · obtain ⟨K, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    rw [List.range_succ, List.map_append, List.getLast?_append]
    simpa using hl
  · intro u hu
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hu
    exact hpos j
  · simp only [List.length_map, List.length_range] at hk
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simpa using hadj k

/-! ### The instance -/

private abbrev Inst := ExactCoverBy3Sets.ExactCoverBy3SetsInstance

-- The number of sets.
private def nS (i : Inst) : ℕ := i.2.length

-- The number of sets of a cover, capped by the number of sets.
private def qq (i : Inst) : ℕ := min i.1 i.2.length

-- The last slot of the branches.
private def T (i : Inst) : ℕ := 6 * qq i + 4

-- The number of processors.
private def mP (i : Inst) : ℕ := 2 * nS i + qq i + 4

-- The number of sets containing `x`.
private def deg (i : Inst) (x : ℕ) : ℕ := (i.2.filter fun s => decide (x ∈ s)).length

-- The room left to the gadgets at slot `2k + 2`.
private def capE (i : Inst) (k : ℕ) : ℕ := if k = 0 then qq i else nS i + deg i (k - 1) - 1

-- The room left to the gadgets at slot `2k + 3`.
private def capO (i : Inst) (k : ℕ) : ℕ := if k < 3 * qq i then nS i + 1 else nS i - qq i

-- The numbers of nodes of the levels of the first frame branch.
private def wA (i : Inst) (j : ℕ) : ℕ :=
  if j % 2 = 1 ∧ j ≤ 6 * qq i + 1 then mP i - 2 - capE i (j / 2) else 1

-- The numbers of nodes of the levels of the second frame branch.
private def wB (i : Inst) (j : ℕ) : ℕ :=
  if j % 2 = 0 ∧ 2 ≤ j ∧ j ≤ 6 * qq i + 2 then mP i - 2 - capO i (j / 2 - 1) else 1

-- The numbers of nodes of the levels of the gadget of a set `s`.
private def wG (q : ℕ) (s : List ℕ) (j : ℕ) : ℕ :=
  if j % 2 = 1 ∧ j < 6 * q ∧ j / 2 ∈ s then 2 else 1

private def labA (i : Inst) : List Lab :=
  (List.range (T i)).flatMap fun j => List.replicate (wA i j) (2, 0, j)

private def labB (i : Inst) : List Lab :=
  (List.range (T i)).flatMap fun j => List.replicate (wB i j) (3, 0, j)

private def labGad (q : ℕ) (s : List ℕ) (c : ℕ) : List Lab :=
  (List.range (6 * q + 1)).flatMap fun j => List.replicate (wG q s j) (6, c, j)

private def labFill (i : Inst) : List Lab := (List.range (6 * qq i + 2)).map fun j => (6, nS i, j)

private def labG (i : Inst) : List Lab :=
  (4, 0, 0) :: ((i.2.zipIdx.flatMap fun p => labGad (qq i) p.1 p.2) ++ labFill i ++ [(5, 0, 0)])

-- The labels of the tasks, in the numbering of the graph `hTop`.
private def labels (i : Inst) : List Lab :=
  (0, 0, 0) :: (labA i ++ labB i ++ labG i ++ [(1, 0, 0)])

-- The order of the tasks, on their labels.
private def ord (a b : Lab) : Bool :=
  (decide (a.1 = 0) && !decide (b.1 = 0)) || (decide (b.1 = 1) && !decide (a.1 = 1)) ||
    (decide (a.1 = b.1) && (decide (a.1 = 2) || decide (a.1 = 3)) && decide (a.2.2 < b.2.2)) ||
    (decide (a.1 = 4) && (decide (b.1 = 5) || decide (b.1 = 6))) ||
    (decide (a.1 = 6) && decide (b.1 = 5)) ||
    (decide (a.1 = 6) && decide (b.1 = 6) && decide (a.2.1 = b.2.1) && decide (a.2.2 < b.2.2))

private def hA (i : Inst) : HPG := wchain ((List.range (T i)).map (wA i))

private def hB (i : Inst) : HPG := wchain ((List.range (T i)).map (wB i))

private def hGad (q : ℕ) (s : List ℕ) : HPG := wchain ((List.range (6 * q + 1)).map (wG q s))

private def hFill (q : ℕ) : HPG := wchain (List.replicate (6 * q + 2) 1)

private def hG (i : Inst) : HPG := .diamond .node (brs (i.2.map (hGad (qq i))) (hFill (qq i))) .node

private def hTop (i : Inst) : HPG := .diamond .node (brs [hA i, hB i] (hG i)) .node

/-! ### The labels describe the graph -/

private theorem deg_le (i : Inst) (x : ℕ) : deg i x ≤ nS i := List.length_filter_le _ _

private theorem qq_le (i : Inst) : qq i ≤ nS i := min_le_right _ _

private theorem capE_le (i : Inst) (k : ℕ) : capE i k + 3 ≤ mP i := by
  have := deg_le i (k - 1)
  have := qq_le i
  unfold capE mP
  split_ifs <;> omega

private theorem capO_le (i : Inst) (k : ℕ) : capO i k + 3 ≤ mP i := by
  unfold capO mP
  split_ifs <;> omega

private theorem one_le_wA (i : Inst) (j : ℕ) : 1 ≤ wA i j := by
  have := capE_le i (j / 2)
  unfold wA
  split_ifs <;> omega

private theorem one_le_wB (i : Inst) (j : ℕ) : 1 ≤ wB i j := by
  have := capO_le i (j / 2 - 1)
  unfold wB
  split_ifs <;> omega

private theorem one_le_wG (q : ℕ) (s : List ℕ) (j : ℕ) : 1 ≤ wG q s j := by
  unfold wG
  split_ifs <;> omega

private theorem hlab_A (i : Inst) : HLab ord (hA i) (labA i) := by
  have h := chain_hlab ord (fun j => (2, 0, j)) (fun j j' => by simp [ord])
    ((List.range (T i)).map (wA i)) (good_range _ _ (by unfold T; omega) (by simp [wA])
      (by unfold wA T; split_ifs <;> omega) (one_le_wA i)
      (fun j => by unfold wA; split_ifs <;> omega))
  rw [lvls_range, List.map_flatMap] at h
  simpa only [hA, labA, List.map_replicate] using h

private theorem hlab_B (i : Inst) : HLab ord (hB i) (labB i) := by
  have h := chain_hlab ord (fun j => (3, 0, j)) (fun j j' => by simp [ord])
    ((List.range (T i)).map (wB i)) (good_range _ _ (by unfold T; omega) (by simp [wB])
      (by unfold wB T; split_ifs <;> omega) (one_le_wB i)
      (fun j => by unfold wB; split_ifs <;> omega))
  rw [lvls_range, List.map_flatMap] at h
  simpa only [hB, labB, List.map_replicate] using h

private theorem hlab_gad (q : ℕ) (s : List ℕ) (c : ℕ) : HLab ord (hGad q s) (labGad q s c) := by
  have h := chain_hlab ord (fun j => (6, c, j)) (fun j j' => by simp [ord])
    ((List.range (6 * q + 1)).map (wG q s)) (good_range _ _ (by omega) (by simp [wG])
      (by unfold wG; split_ifs <;> omega) (one_le_wG q s)
      (fun j => by unfold wG; split_ifs <;> omega))
  rw [lvls_range, List.map_flatMap] at h
  simpa only [hGad, labGad, List.map_replicate] using h

private theorem hlab_fill (i : Inst) : HLab ord (hFill (qq i)) (labFill i) := by
  have h := chain_hlab ord (fun j => (6, nS i, j)) (fun j j' => by simp [ord])
    ((List.range (6 * qq i + 2)).map fun _ => 1) (good_range _ _ (by omega) rfl rfl
      (fun _ => le_rfl) (fun _ => Or.inl rfl))
  rw [lvls_range] at h
  simpa [hFill, labFill, List.map_const'] using h

private theorem mem_labA {i : Inst} {a : Lab} (h : a ∈ labA i) :
    a.1 = 2 ∧ a.2.1 = 0 ∧ a.2.2 < T i := by
  simp only [labA, List.mem_flatMap, List.mem_range, List.mem_replicate] at h
  obtain ⟨j, hj, -, rfl⟩ := h
  exact ⟨rfl, rfl, hj⟩

private theorem mem_labB {i : Inst} {a : Lab} (h : a ∈ labB i) :
    a.1 = 3 ∧ a.2.1 = 0 ∧ a.2.2 < T i := by
  simp only [labB, List.mem_flatMap, List.mem_range, List.mem_replicate] at h
  obtain ⟨j, hj, -, rfl⟩ := h
  exact ⟨rfl, rfl, hj⟩

private theorem mem_labGad {q : ℕ} {s : List ℕ} {c : ℕ} {a : Lab} (h : a ∈ labGad q s c) :
    a.1 = 6 ∧ a.2.1 = c ∧ a.2.2 < 6 * q + 1 := by
  simp only [labGad, List.mem_flatMap, List.mem_range, List.mem_replicate] at h
  obtain ⟨j, hj, -, rfl⟩ := h
  exact ⟨rfl, rfl, hj⟩

private theorem mem_labFill {i : Inst} {a : Lab} (h : a ∈ labFill i) :
    a.1 = 6 ∧ a.2.1 = nS i ∧ a.2.2 < 6 * qq i + 2 := by
  simp only [labFill, List.mem_map, List.mem_range] at h
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨rfl, rfl, hj⟩

private theorem mem_labGads {i : Inst} {a : Lab}
    (h : a ∈ i.2.zipIdx.flatMap fun p => labGad (qq i) p.1 p.2) :
    a.1 = 6 ∧ a.2.1 < nS i ∧ a.2.2 < 6 * qq i + 1 := by
  obtain ⟨p, hp, ha⟩ := List.mem_flatMap.mp h
  obtain ⟨h1, h2, h3⟩ := mem_labGad ha
  exact ⟨h1, h2 ▸ (List.mem_zipIdx' hp).1, h3⟩

private theorem mem_labG {i : Inst} {a : Lab} (h : a ∈ labG i) :
    a = (4, 0, 0) ∨ a = (5, 0, 0) ∨ (a.1 = 6 ∧ a.2.1 ≤ nS i) := by
  simp only [labG, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with h | (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨(mem_labGads h).1, (mem_labGads h).2.1.le⟩)
  · exact Or.inr (Or.inr ⟨(mem_labFill h).1, (mem_labFill h).2.1.le⟩)
  · exact Or.inr (Or.inl h)

private theorem apart_six {L L' : List Lab} {c c' : ℕ} (h : ∀ a ∈ L, a.1 = 6 ∧ a.2.1 = c)
    (h' : ∀ b ∈ L', b.1 = 6 ∧ b.2.1 = c') (hc : c ≠ c') : Apart ord L L' := by
  intro a ha b hb
  obtain ⟨a1, a2⟩ := h a ha
  obtain ⟨b1, b2⟩ := h' b hb
  constructor <;> simp [ord, a1, a2, b1, b2, hc, Ne.symm hc]

private theorem hlab_G (i : Inst) : HLab ord (hG i) (labG i) := by
  have hfst : (i.2.zipIdx.map fun p => (hGad (qq i) p.1, labGad (qq i) p.1 p.2)).map Prod.fst =
      i.2.map (hGad (qq i)) := by
    rw [List.map_map]
    conv_rhs => rw [← List.zipIdx_map_fst 0 i.2, List.map_map]
    rfl
  have hsnd : ((i.2.zipIdx.map fun p => (hGad (qq i) p.1, labGad (qq i) p.1 p.2)).map
      Prod.snd).flatten = i.2.zipIdx.flatMap fun p => labGad (qq i) p.1 p.2 := by
    rw [List.map_map, List.flatMap_def]
    rfl
  have hlt : i.2.zipIdx.Pairwise fun p p' => p.2 < p'.2 := by
    have := List.pairwise_lt_range' (s := 0) (n := i.2.length)
    rw [← List.zipIdx_map_snd 0 i.2, List.pairwise_map] at this
    exact this
  have hb := brs_spec ord (i.2.zipIdx.map fun p => (hGad (qq i) p.1, labGad (qq i) p.1 p.2))
    (hFill (qq i)) (labFill i) (fun p hp => by
      obtain ⟨p', -, rfl⟩ := List.mem_map.mp hp
      exact hlab_gad _ _ _) (hlab_fill i) (by
      rw [List.map_map, List.pairwise_append]
      refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
      · rw [List.pairwise_map]
        refine hlt.imp fun {p p'} hpp => ?_
        exact apart_six (fun a ha => (mem_labGad ha).imp_right And.left)
          (fun b hb => (mem_labGad hb).imp_right And.left) hpp.ne
      · intro L hL L' hL'
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hL
        rw [List.mem_singleton] at hL'
        subst hL'
        exact apart_six (fun a ha => (mem_labGad ha).imp_right And.left)
          (fun b hb => (mem_labFill hb).imp_right And.left) (List.mem_zipIdx' hp).1.ne)
  rw [hfst, hsnd] at hb
  have h := diamond_spec ord _ _ (4, 0, 0) (5, 0, 0) hb rfl rfl rfl rfl (fun a ha => by
    have h6 : a.1 = 6 := by
      rcases List.mem_append.mp ha with ha | ha
      · exact (mem_labGads ha).1
      · exact (mem_labFill ha).1
    simp [ord, h6])
  simpa only [hG, labG] using h

private theorem hlab_top (i : Inst) : HLab ord (hTop i) (labels i) := by
  have hb := brs_spec ord [(hA i, labA i), (hB i, labB i)] (hG i) (labG i) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hlab_A i
      · exact hlab_B i) (hlab_G i) (by
      have hAB : Apart ord (labA i) (labB i) := by
        intro a ha b hb
        have := (mem_labA ha).1
        have := (mem_labB hb).1
        constructor <;> simp [ord, *]
      have hAG : Apart ord (labA i) (labG i) := by
        intro a ha b hb
        have := (mem_labA ha).1
        rcases mem_labG hb with rfl | rfl | ⟨h6, -⟩ <;> constructor <;> simp [ord, *]
      have hBG : Apart ord (labB i) (labG i) := by
        intro a ha b hb
        have := (mem_labB ha).1
        rcases mem_labG hb with rfl | rfl | ⟨h6, -⟩ <;> constructor <;> simp [ord, *]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
      · intro L hL
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl
        · exact hAB
        · exact hAG
      · intro L hL
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        subst hL
        exact hBG)
  have h := diamond_spec ord _ _ (0, 0, 0) (1, 0, 0) hb rfl rfl rfl rfl (fun a ha => by
    have h6 : 2 ≤ a.1 := by
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      · have := (mem_labA ha).1; omega
      · have := (mem_labB ha).1; omega
      · rcases mem_labG ha with rfl | rfl | ⟨h6, -⟩ <;> simp_all
    have h0 : a.1 ≠ 0 := by omega
    have h1 : a.1 ≠ 1 := by omega
    simp [ord, h0, h1])
  simpa [hTop, labels, List.append_assoc] using h

/-! ### The target instance and its well-formedness -/

private def pairsOf (L : List Lab) : List (ℕ × ℕ) :=
  L.zipIdx.flatMap fun p => L.zipIdx.flatMap fun r => if ord p.1 r.1 then [(p.2, r.2)] else []

private theorem mem_pairsOf {L : List Lab} {x y : ℕ} :
    (x, y) ∈ pairsOf L ↔ x < L.length ∧ y < L.length ∧ ord (L.getD x d0) (L.getD y d0) = true := by
  simp only [pairsOf, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, r, hr, h⟩
    split_ifs at h with ho
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hp1, hp2⟩ := List.mem_zipIdx' hp
      obtain ⟨hr1, hr2⟩ := List.mem_zipIdx' hr
      refine ⟨hp1, hr1, ?_⟩
      rw [List.getD_eq_getElem _ _ hp1, List.getD_eq_getElem _ _ hr1, ← hp2, ← hr2]
      exact ho
    · simp at h
  · rintro ⟨hx, hy, h⟩
    rw [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy] at h
    refine ⟨(L[x], x), List.mem_zipIdx_iff_getElem?.mpr (by simp [hx]), (L[y], y),
      List.mem_zipIdx_iff_getElem?.mpr (by simp [hy]), ?_⟩
    simp [h]

private def target (i : Inst) : PrecedenceConstrainedSchedulingInstance :=
  ((labels i).map fun _ => 1, mP i, pairsOf (labels i), T i + 2)

private theorem length_target (i : Inst) : (target i).1.length = (labels i).length := by
  simp [target]

private theorem taskLength_target (i : Inst) (a : Task (target i)) :
    taskLength (target i) a = 1 := by
  rw [taskLength, List.get_eq_getElem]
  simp [target]

private theorem lt_labels (i : Inst) (a : Task (target i)) : (a : ℕ) < (labels i).length := by
  have := a.isLt
  simpa [target] using this

private theorem prec_target (i : Inst) (a b : Task (target i)) :
    Prec (target i) a b ↔ ord ((labels i).getD a d0) ((labels i).getD b d0) = true := by
  change ((a : ℕ), (b : ℕ)) ∈ pairsOf (labels i) ↔ _
  rw [mem_pairsOf]
  exact ⟨fun h => h.2.2, fun h => ⟨lt_labels i a, lt_labels i b, h⟩⟩

private theorem ord_irrefl (a : Lab) : ord a a = false := by
  simp [ord]
  omega

private theorem ord_trans {a b c : Lab} (h1 : ord a b = true) (h2 : ord b c = true) :
    ord a c = true := by
  simp only [ord, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h1 h2 ⊢
  omega

private theorem target_wellFormed (i : Inst) : WellFormed (target i) := by
  refine ⟨⟨fun l hl => ?_, by simp [target, mP], fun p hp => ?_, ?_, by simp [target]⟩, ?_⟩
  · simp only [target, List.mem_map] at hl
    obtain ⟨-, -, rfl⟩ := hl
    rfl
  · obtain ⟨x, y⟩ := p
    have := mem_pairsOf.mp hp
    rw [length_target]
    exact ⟨this.1, this.2.1⟩
  · refine { irrefl := fun a ha => ?_, trans := fun a b c hab hbc => ?_ }
    · rw [prec_target, ord_irrefl] at ha
      exact absurd ha (by simp)
    · rw [prec_target] at hab hbc ⊢
      exact ord_trans hab hbc
  · obtain ⟨hs, hb⟩ := hlab_top i
    refine ⟨hTop i, finCongr (by rw [length_target, hs]), fun a b => ?_⟩
    rw [prec_target, hb]
    simp only [finCongr_apply, Fin.val_cast]
    simp [lt_labels i a, lt_labels i b]

/-! ### Schedules and covers -/

-- A cover by indices: `q` sets covering every element exactly once.
private def Cover (i : Inst) (A : Finset ℕ) : Prop :=
  (∀ c ∈ A, c < nS i) ∧ A.card = qq i ∧
    ∀ x < 3 * qq i, (A.filter fun c => x ∈ i.2.getD c []).card = 1

/-! ### Counting tasks by label -/

private theorem countP_eq_sum {α : Type} (L : List α) (d : α) (p : α → Bool) :
    L.countP p = ∑ k ∈ Finset.range L.length, if p (L.getD k d) then 1 else 0 := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L a ih =>
    rw [List.countP_append, List.length_append, List.length_singleton, Finset.sum_range_succ,
      Finset.sum_congr rfl fun k hk => by rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hk)],
      ← ih]
    simp

private theorem card_tasks (i : Inst) (p : Lab → Bool) :
    (Finset.univ.filter fun t : Task (target i) => p ((labels i).getD t d0) = true).card =
      (labels i).countP p := by
  rw [Finset.card_filter, countP_eq_sum _ d0,
    Fin.sum_univ_eq_sum_range (fun k => if p ((labels i).getD k d0) = true then 1 else 0)]
  simp [target]

private theorem sum_list_range (K : ℕ) (f : ℕ → ℕ) :
    ((List.range K).map f).sum = ∑ j ∈ Finset.range K, f j := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]

private theorem countP_blocks (K : ℕ) (w : ℕ → ℕ) (tag : ℕ → Lab) (p : Lab → Bool) :
    ((List.range K).flatMap fun j => List.replicate (w j) (tag j)).countP p =
      ∑ j ∈ Finset.range K, if p (tag j) then w j else 0 := by
  rw [List.countP_flatMap, ← sum_list_range]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [List.countP_replicate]

private theorem countP_map_range (K : ℕ) (tag : ℕ → Lab) (p : Lab → Bool) :
    ((List.range K).map tag).countP p = ∑ j ∈ Finset.range K, if p (tag j) then 1 else 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.countP_append, ih, Finset.sum_range_succ]
    simp [List.countP_cons]

private theorem sum_zipIdx (S : List (List ℕ)) : ∀ (F : List ℕ → ℕ → ℕ),
    (S.zipIdx.map fun p => F p.1 p.2).sum = ∑ c ∈ Finset.range S.length, F (S.getD c []) c := by
  induction S with
  | nil => simp
  | cons a S ih =>
    intro F
    rw [List.zipIdx_cons, List.zipIdx_succ, List.map_cons, List.map_map, List.sum_cons,
      List.length_cons, Finset.sum_range_succ']
    have := ih (fun s c => F s (c + 1))
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [add_comm, ← this]
    rfl

private theorem sum_ite_shift (K d u : ℕ) (w : ℕ → ℕ) :
    (∑ j ∈ Finset.range K, if j + d = u then w j else 0) =
      if d ≤ u ∧ u - d < K then w (u - d) else 0 := by
  have h : ∀ j ∈ Finset.range K, (if j + d = u then w j else 0) =
      if u - d = j ∧ d ≤ u then w j else 0 := by
    intro j _
    congr 1
    apply propext
    omega
  rw [Finset.sum_congr rfl h]
  by_cases hd : d ≤ u
  · simp only [hd, and_true]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, true_and]
  · simp [hd]

-- The shift of the gadget `c`: `0` for a chosen set, `1` otherwise.
private def sh (i : Inst) (A : Finset ℕ) (c : ℕ) : ℕ := if c < nS i ∧ c ∉ A then 1 else 0

-- The start time of a task, by its label.
private def slotOf (i : Inst) (A : Finset ℕ) (l : Lab) : ℕ :=
  if l.1 = 0 then 0 else if l.1 = 1 then T i + 1 else if l.1 = 2 ∨ l.1 = 3 then l.2.2 + 1
  else if l.1 = 4 then 1 else if l.1 = 5 then T i else l.2.2 + 2 + sh i A l.2.1

-- The load of the gadgets at slot `u`.
private def gload (i : Inst) (A : Finset ℕ) (u : ℕ) : ℕ :=
  ∑ c ∈ Finset.range (nS i), if 2 + sh i A c ≤ u ∧ u - (2 + sh i A c) < 6 * qq i + 1 then
    wG (qq i) (i.2.getD c []) (u - (2 + sh i A c)) else 0

private theorem countP_slot (i : Inst) (A : Finset ℕ) (u : ℕ) :
    (labels i).countP (fun l => decide (slotOf i A l = u)) =
      (if 0 = u then 1 else 0) + (if 1 ≤ u ∧ u - 1 < T i then wA i (u - 1) else 0) +
      (if 1 ≤ u ∧ u - 1 < T i then wB i (u - 1) else 0) + (if 1 = u then 1 else 0) +
      gload i A u + (if 2 ≤ u ∧ u - 2 < 6 * qq i + 2 then 1 else 0) +
      (if T i = u then 1 else 0) + (if T i + 1 = u then 1 else 0) := by
  have hT : T i ≠ 0 := by unfold T; omega
  simp only [labels, labG, List.countP_cons, List.countP_append, List.countP_nil]
  rw [labA, labB, labFill, countP_blocks, countP_blocks, countP_map_range, List.countP_flatMap]
  rw [show ((List.countP fun l => decide (slotOf i A l = u)) ∘ fun p : List ℕ × ℕ =>
      labGad (qq i) p.1 p.2) = fun p => (labGad (qq i) p.1 p.2).countP
        (fun l => decide (slotOf i A l = u)) from rfl,
    sum_zipIdx i.2 (fun s c => (labGad (qq i) s c).countP (fun l => decide (slotOf i A l = u)))]
  simp only [labGad, countP_blocks]
  have hs6 : ∀ c j, slotOf i A (6, c, j) = j + (2 + sh i A c) := by
    intro c j
    simp only [slotOf]
    simp
    omega
  have hsN : sh i A (nS i) = 0 := by simp [sh]
  have hs2 : ∀ j, slotOf i A (2, 0, j) = j + 1 := by intro j; simp [slotOf]
  have hs3 : ∀ j, slotOf i A (3, 0, j) = j + 1 := by intro j; simp [slotOf]
  simp only [hs2, hs3, hs6, hsN, decide_eq_true_eq, Nat.add_zero]
  rw [sum_ite_shift, sum_ite_shift, sum_ite_shift (w := fun _ => 1)]
  rw [Finset.sum_congr rfl fun c _ => sum_ite_shift _ _ _ _]
  have hs0 : slotOf i A (0, 0, 0) = 0 := by simp [slotOf]
  have hs1 : slotOf i A (1, 0, 0) = T i + 1 := by simp [slotOf]
  have hs4 : slotOf i A (4, 0, 0) = 1 := by simp [slotOf]
  have hs5 : slotOf i A (5, 0, 0) = T i := by simp [slotOf]
  simp only [hs0, hs1, hs4, hs5, gload, nS]
  omega

private theorem mem_labels {i : Inst} {a b c : ℕ} (h : (a, b, c) ∈ labels i) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 4 ∧ b = 0 ∧ c = 0) ∨
      (a = 5 ∧ b = 0 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c < T i) ∨ (a = 3 ∧ b = 0 ∧ c < T i) ∨
      (a = 6 ∧ b < nS i ∧ c < 6 * qq i + 1) ∨ (a = 6 ∧ b = nS i ∧ c < 6 * qq i + 2) := by
  simp only [labels, labG, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  rcases h with h | ((h | h) | h | (h | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_labA h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_labB h))))))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_labGads h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_labFill h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inl h)

private theorem sh_le (i : Inst) (A : Finset ℕ) (c : ℕ) : sh i A c ≤ 1 := by
  unfold sh
  split_ifs <;> omega

private theorem slotOf_le {i : Inst} (A : Finset ℕ) {l : Lab} (h : l ∈ labels i) :
    slotOf i A l ≤ T i + 1 := by
  have := sh_le i A l.2.1
  obtain ⟨a, b, c⟩ := l
  rcases mem_labels h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, h2⟩ | ⟨rfl, rfl, h2⟩ | ⟨rfl, h2, h3⟩ | ⟨rfl, rfl, h3⟩ <;>
    simp_all [slotOf, T] <;> omega

private theorem slotOf_ord {i : Inst} (A : Finset ℕ) {l l' : Lab} (h : l ∈ labels i)
    (h' : l' ∈ labels i) (ho : ord l l' = true) : slotOf i A l + 1 ≤ slotOf i A l' := by
  have s1 := sh_le i A l.2.1
  have s2 := sh_le i A l'.2.1
  obtain ⟨a, b, c⟩ := l
  obtain ⟨a', b', c'⟩ := l'
  have hsN : sh i A (nS i) = 0 := by simp [sh]
  rcases mem_labels h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, h2⟩ | ⟨rfl, rfl, h2⟩ | ⟨rfl, h2, h3⟩ | ⟨rfl, rfl, h3⟩ <;>
  rcases mem_labels h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, h2'⟩ | ⟨rfl, rfl, h2'⟩ | ⟨rfl, h2', h3'⟩ | ⟨rfl, hb', h3'⟩ <;>
    simp_all [slotOf, T, ord] <;> omega

private theorem wA_even (i : Inst) (k : ℕ) : wA i (2 * k) = 1 := by
  unfold wA
  split_ifs <;> omega

private theorem wA_odd (i : Inst) {k : ℕ} (hk : k ≤ 3 * qq i) :
    wA i (2 * k + 1) = mP i - 2 - capE i k := by
  unfold wA
  rw [ite_eq_left ⟨by omega, by omega⟩, show (2 * k + 1) / 2 = k by omega]

private theorem wA_odd_big (i : Inst) {k : ℕ} (hk : 3 * qq i < k) : wA i (2 * k + 1) = 1 := by
  unfold wA
  split_ifs <;> omega

private theorem wB_odd (i : Inst) (k : ℕ) : wB i (2 * k + 1) = 1 := by
  unfold wB
  split_ifs <;> omega

private theorem wB_zero (i : Inst) : wB i 0 = 1 := by
  simp [wB]

private theorem wB_even (i : Inst) {k : ℕ} (hk : k ≤ 3 * qq i) :
    wB i (2 * k + 2) = mP i - 2 - capO i k := by
  unfold wB
  rw [ite_eq_left ⟨by omega, by omega, by omega⟩, show (2 * k + 2) / 2 - 1 = k by omega]

private theorem wG_even (q : ℕ) (s : List ℕ) (k : ℕ) : wG q s (2 * k) = 1 := by
  unfold wG
  split_ifs with h <;> omega

private theorem wG_odd (q : ℕ) (s : List ℕ) {k : ℕ} (hk : k < 3 * q) :
    wG q s (2 * k + 1) = if k ∈ s then 2 else 1 := by
  unfold wG
  by_cases hs : k ∈ s
  · rw [ite_eq_left ⟨by omega, by omega, by rwa [show (2 * k + 1) / 2 = k by omega]⟩,
      ite_eq_left hs]
  · rw [ite_eq_right (fun h => hs (by
      have := h.2.2
      rwa [show (2 * k + 1) / 2 = k by omega] at this)),
      ite_eq_right hs]

private theorem sh_of_lt {i : Inst} (A : Finset ℕ) {c : ℕ} (hc : c < nS i) :
    sh i A c = if c ∈ A then 0 else 1 := by
  unfold sh
  by_cases h : c ∈ A <;> simp [h, hc]

private theorem gload_lt2 {i : Inst} (A : Finset ℕ) {u : ℕ} (hu : u < 2) : gload i A u = 0 := by
  unfold gload
  apply Finset.sum_eq_zero
  intro c _
  rw [ite_eq_right (by omega)]

private theorem gload_ge {i : Inst} (A : Finset ℕ) {u : ℕ} (hu : 6 * qq i + 4 ≤ u) :
    gload i A u = 0 := by
  unfold gload
  apply Finset.sum_eq_zero
  intro c _
  have := sh_le i A c
  rw [ite_eq_right (by omega)]

private theorem gload_two {i : Inst} {A : Finset ℕ} (hA : ∀ c ∈ A, c < nS i) :
    gload i A 2 = A.card := by
  unfold gload
  rw [Finset.sum_congr rfl (g := fun c => if c ∈ A then 1 else 0)]
  · rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨hA c h, h⟩⟩
  · intro c hc
    rw [sh_of_lt A (Finset.mem_range.mp hc)]
    by_cases h : c ∈ A
    · simp only [h, ↓reduceIte, Nat.add_zero, le_refl, Nat.sub_self, true_and]
      rw [ite_eq_left (by omega)]
      exact wG_even _ _ 0
    · simp [h]

private theorem gload_last {i : Inst} {A : Finset ℕ} (hA : ∀ c ∈ A, c < nS i) :
    gload i A (6 * qq i + 3) = nS i - A.card := by
  unfold gload
  rw [Finset.sum_congr rfl (g := fun c => if c ∈ A then 0 else 1)]
  · rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, smul_eq_mul, mul_one, zero_add]
    have h1 : ((Finset.range (nS i)).filter fun c => c ∈ A) = A := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun h => ⟨hA c h, h⟩⟩
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (nS i))
      (fun c => c ∈ A)
    rw [h1, Finset.card_range] at h2
    omega
  · intro c hc
    rw [sh_of_lt A (Finset.mem_range.mp hc)]
    by_cases h : c ∈ A
    · simp only [h, ↓reduceIte, Nat.add_zero]
      rw [ite_eq_right (by omega)]
    · simp only [h, ↓reduceIte]
      rw [ite_eq_left (by omega), show 6 * qq i + 3 - (2 + 1) = 2 * (3 * qq i) by omega]
      exact wG_even _ _ _

private theorem gload_odd {i : Inst} {A : Finset ℕ} (hA : ∀ c ∈ A, c < nS i) {x : ℕ}
    (hx : x < 3 * qq i) :
    gload i A (2 * x + 3) = nS i + (A.filter fun c => x ∈ i.2.getD c []).card := by
  unfold gload
  rw [Finset.sum_congr rfl (g := fun c => 1 + if c ∈ A ∧ x ∈ i.2.getD c [] then 1 else 0)]
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      Finset.sum_boole, Nat.cast_id]
    congr 2
    ext c
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hA c h.1, h⟩⟩
  · intro c hc
    rw [sh_of_lt A (Finset.mem_range.mp hc)]
    by_cases h : c ∈ A
    · simp only [h, ↓reduceIte, Nat.add_zero, true_and]
      rw [ite_eq_left (by omega), show 2 * x + 3 - 2 = 2 * x + 1 by omega, wG_odd _ _ hx]
      split_ifs <;> rfl
    · simp only [h, ↓reduceIte, false_and]
      rw [ite_eq_left (by omega), show 2 * x + 3 - (2 + 1) = 2 * x by omega, wG_even]

private theorem gload_even {i : Inst} {A : Finset ℕ} {x : ℕ} (hx : x < 3 * qq i) :
    gload i A (2 * x + 4) =
      nS i + ((Finset.range (nS i)).filter fun c => c ∉ A ∧ x ∈ i.2.getD c []).card := by
  unfold gload
  rw [Finset.sum_congr rfl (g := fun c => 1 + if c ∉ A ∧ x ∈ i.2.getD c [] then 1 else 0)]
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      Finset.sum_boole, Nat.cast_id]
  · intro c hc
    rw [sh_of_lt A (Finset.mem_range.mp hc)]
    by_cases h : c ∈ A
    · simp only [h, ↓reduceIte, Nat.add_zero, not_true_eq_false, false_and]
      rw [ite_eq_left (by omega), show 2 * x + 4 - 2 = 2 * (x + 1) by omega, wG_even]
    · simp only [h, ↓reduceIte, not_false_eq_true, true_and]
      rw [ite_eq_left (by omega), show 2 * x + 4 - (2 + 1) = 2 * x + 1 by omega, wG_odd _ _ hx]
      split_ifs <;> rfl

private theorem deg_eq (i : Inst) (x : ℕ) :
    deg i x = ((Finset.range (nS i)).filter fun c => x ∈ i.2.getD c []).card := by
  rw [deg, ← List.countP_eq_length_filter, countP_eq_sum _ [], Finset.card_filter]
  simp [nS]

private theorem deg_split {i : Inst} {A : Finset ℕ} (hA : ∀ c ∈ A, c < nS i) (x : ℕ) :
    deg i x = (A.filter fun c => x ∈ i.2.getD c []).card +
      ((Finset.range (nS i)).filter fun c => c ∉ A ∧ x ∈ i.2.getD c []).card := by
  rw [deg_eq, ← Finset.card_filter_add_card_filter_not
    (s := (Finset.range (nS i)).filter fun c => x ∈ i.2.getD c []) (fun c => c ∈ A),
    Finset.filter_filter, Finset.filter_filter]
  congr 2
  · ext c
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hA c h.1, h.2, h.1⟩⟩
  · ext c
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩

private theorem capO_lt (i : Inst) {k : ℕ} (hk : k < 3 * qq i) : capO i k = nS i + 1 := by
  simp [capO, hk]

private theorem load_le {i : Inst} {A : Finset ℕ} (hA : Cover i A) (u : ℕ) :
    (labels i).countP (fun l => decide (slotOf i A l = u)) ≤ mP i := by
  obtain ⟨hA1, hA2, hA3⟩ := hA
  rw [countP_slot]
  have hqN := qq_le i
  have hm : mP i = 2 * nS i + qq i + 4 := rfl
  have hT : T i = 6 * qq i + 4 := rfl
  have hA0 : wA i 0 = 1 := by simpa using wA_even i 0
  have hB0 : wB i 0 = 1 := wB_zero i
  by_cases h0 : u < 2
  · rw [gload_lt2 A h0]
    interval_cases u
    · simp only [↓reduceIte]
      split_ifs <;> omega
    · simp only [hA0, hB0, Nat.sub_self]
      split_ifs <;> omega
  by_cases h1 : 6 * qq i + 4 ≤ u
  · rw [gload_ge A h1]
    by_cases hu : u = 6 * qq i + 4
    · subst hu
      rw [show 6 * qq i + 4 - 1 = 2 * (3 * qq i + 1) + 1 by omega, wA_odd_big i (by omega), wB_odd]
      split_ifs <;> omega
    · split_ifs <;> omega
  by_cases h2 : u = 2
  · subst h2
    rw [gload_two hA1, hA2, show 2 - 1 = 2 * 0 + 1 by rfl, wA_odd i (by omega), wB_odd]
    have : capE i 0 = qq i := by simp [capE]
    have hc := capE_le i 0
    rw [this] at hc ⊢
    split_ifs <;> first | omega | (exfalso; assumption)
  by_cases h3 : u = 6 * qq i + 3
  · subst h3
    rw [gload_last hA1, hA2, show 6 * qq i + 3 - 1 = 2 * (3 * qq i) + 2 by omega,
      wB_even i le_rfl]
    rw [show 2 * (3 * qq i) + 2 = 2 * (3 * qq i + 1) by ring, wA_even]
    have : capO i (3 * qq i) = nS i - qq i := by simp [capO]
    have hc := capO_le i (3 * qq i)
    rw [this] at hc ⊢
    split_ifs <;> first | omega | (exfalso; assumption)
  obtain ⟨x, hx | hx⟩ : ∃ x, u = 2 * x + 3 ∨ u = 2 * x + 4 := ⟨(u - 3) / 2, by omega⟩
  · subst hx
    have hx3 : x < 3 * qq i := by omega
    rw [gload_odd hA1 hx3, hA3 x hx3, show 2 * x + 3 - 1 = 2 * x + 2 by omega,
      wB_even i (by omega), capO_lt i hx3, show 2 * x + 2 = 2 * (x + 1) by ring, wA_even]
    have hc := capO_le i x
    rw [capO_lt i hx3] at hc
    split_ifs <;> first | omega | (exfalso; assumption)
  · subst hx
    have hx3 : x < 3 * qq i := by omega
    have hsplit := deg_split hA1 x
    rw [hA3 x hx3] at hsplit
    rw [gload_even hx3, show 2 * x + 4 - 1 = 2 * (x + 1) + 1 by omega, wA_odd i (by omega), wB_odd]
    have hc := capE_le i (x + 1)
    have hce : capE i (x + 1) = nS i + deg i x - 1 := by
      unfold capE
      rw [ite_eq_right (Nat.succ_ne_zero x), Nat.add_sub_cancel]
    rw [hce] at hc ⊢
    split_ifs <;> first | omega | (exfalso; assumption)

private theorem feasible_of_cover {i : Inst} {A : Finset ℕ} (hA : Cover i A) :
    PrecedenceConstrainedSchedulingFeasible (target i) := by
  refine ⟨fun t => slotOf i A ((labels i).getD t d0), fun u => ?_, fun t => ?_, fun t t' h => ?_⟩
  · have : running (target i) (fun t => slotOf i A ((labels i).getD t d0)) u =
        Finset.univ.filter fun t : Task (target i) =>
          decide (slotOf i A ((labels i).getD t d0) = u) = true := by
      ext t
      simp only [running, taskLength_target, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq]
      omega
    rw [this, card_tasks i (fun l => decide (slotOf i A l = u))]
    exact load_le hA u
  · rw [taskLength_target]
    have := slotOf_le A (getD_mem (lt_labels i t))
    change slotOf i A ((labels i).getD t d0) + 1 ≤ T i + 2
    omega
  · rw [taskLength_target]
    rw [prec_target] at h
    exact slotOf_ord A (getD_mem (lt_labels i t)) (getD_mem (lt_labels i t')) h

/-! ### From a schedule to a cover -/

private theorem countP_labels (i : Inst) (p : Lab → Bool) :
    (labels i).countP p =
      (if p (0, 0, 0) then 1 else 0) +
      (∑ j ∈ Finset.range (T i), if p (2, 0, j) then wA i j else 0) +
      (∑ j ∈ Finset.range (T i), if p (3, 0, j) then wB i j else 0) +
      (if p (4, 0, 0) then 1 else 0) +
      (∑ c ∈ Finset.range (nS i), ∑ j ∈ Finset.range (6 * qq i + 1),
        if p (6, c, j) then wG (qq i) (i.2.getD c []) j else 0) +
      (∑ j ∈ Finset.range (6 * qq i + 2), if p (6, nS i, j) then 1 else 0) +
      (if p (5, 0, 0) then 1 else 0) + (if p (1, 0, 0) then 1 else 0) := by
  simp only [labels, labG, List.countP_cons, List.countP_append, List.countP_nil]
  rw [labA, labB, labFill, countP_blocks, countP_blocks, countP_map_range, List.countP_flatMap]
  rw [show (List.countP p ∘ fun q : List ℕ × ℕ => labGad (qq i) q.1 q.2) =
      fun q => (labGad (qq i) q.1 q.2).countP p from rfl,
    sum_zipIdx i.2 (fun s c => (labGad (qq i) s c).countP p)]
  simp only [labGad, countP_blocks, nS]
  omega

-- A label of the list, with the task carrying it.
private theorem exists_task {i : Inst} {l : Lab} (h : l ∈ labels i) :
    ∃ t : Task (target i), (labels i).getD t d0 = l := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨k, by simpa [target] using hk⟩, List.getD_eq_getElem _ _ hk⟩

private theorem mem_A {i : Inst} {j : ℕ} (hj : j < T i) : (2, 0, j) ∈ labels i := by
  have : (2, 0, j) ∈ labA i := by
    simp only [labA, List.mem_flatMap, List.mem_range, List.mem_replicate]
    exact ⟨j, hj, by have := one_le_wA i j; omega, rfl⟩
  simp [labels, this]

private theorem mem_B {i : Inst} {j : ℕ} (hj : j < T i) : (3, 0, j) ∈ labels i := by
  have : (3, 0, j) ∈ labB i := by
    simp only [labB, List.mem_flatMap, List.mem_range, List.mem_replicate]
    exact ⟨j, hj, by have := one_le_wB i j; omega, rfl⟩
  simp [labels, this]

private theorem mem_gad {i : Inst} {c j : ℕ} (hc : c < nS i) (hj : j < 6 * qq i + 1) :
    (6, c, j) ∈ labels i := by
  have : (6, c, j) ∈ i.2.zipIdx.flatMap fun p => labGad (qq i) p.1 p.2 := by
    refine List.mem_flatMap.mpr ⟨(i.2.getD c [], c), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?, List.getD_eq_getElem _ _ hc]
      simp [show c < i.2.length from hc]
      rfl
    · simp only [labGad, List.mem_flatMap, List.mem_range, List.mem_replicate]
      exact ⟨j, hj, by have := one_le_wG (qq i) (i.2.getD c []) j; omega, rfl⟩
  simp [labels, labG, this]

private theorem mem_fill {i : Inst} {j : ℕ} (hj : j < 6 * qq i + 2) : (6, nS i, j) ∈ labels i := by
  have : (6, nS i, j) ∈ labFill i := by
    simp only [labFill, List.mem_map, List.mem_range]
    exact ⟨j, hj, rfl⟩
  simp [labels, labG, this]

private theorem mem_s (i : Inst) : (0, 0, 0) ∈ labels i := by simp [labels]

private theorem mem_t (i : Inst) : (1, 0, 0) ∈ labels i := by simp [labels]

private theorem mem_gtop (i : Inst) : (4, 0, 0) ∈ labels i := by simp [labels, labG]

private theorem mem_gbot (i : Inst) : (5, 0, 0) ∈ labels i := by simp [labels, labG]

-- The task of an even gadget level is the only task with its label.
private theorem unique_gad {i : Inst} {c k : ℕ} (hc : c < nS i) (hk : 2 * k < 6 * qq i + 1)
    {t t' : Task (target i)} (ht : (labels i).getD t d0 = (6, c, 2 * k))
    (ht' : (labels i).getD t' d0 = (6, c, 2 * k)) : t = t' := by
  have h1 : (labels i).countP (fun l => decide (l = (6, c, 2 * k))) = 1 := by
    rw [countP_labels]
    have hcN : nS i ≠ c := by omega
    simp only [decide_eq_true_eq, Prod.mk.injEq, hcN, false_and, and_false, ↓reduceIte,
      Finset.sum_const_zero, add_zero, true_and]
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb])
      (fun h => absurd (Finset.mem_range.mpr hc) h)]
    rw [Finset.sum_eq_single (2 * k) (fun b _ hb => by simp [hb])
      (fun h => absurd (Finset.mem_range.mpr hk) h)]
    simp [wG_even]
  have h2 := card_tasks i (fun l => decide (l = (6, c, 2 * k)))
  rw [h1] at h2
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h2
  have m1 : t ∈ Finset.univ.filter fun t : Task (target i) =>
      decide ((labels i).getD t d0 = (6, c, 2 * k)) = true :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ht⟩
  have m2 : t' ∈ Finset.univ.filter fun t : Task (target i) =>
      decide ((labels i).getD t d0 = (6, c, 2 * k)) = true :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ht'⟩
  rw [ha, Finset.mem_singleton] at m1 m2
  rw [m1, m2]

section Schedule

variable {i : Inst} {σ : Task (target i) → ℕ}
  (hdl : ∀ t : Task (target i), σ t + 1 ≤ T i + 2)
  (hpr : ∀ t t' : Task (target i),
    ord ((labels i).getD t d0) ((labels i).getD t' d0) = true → σ t + 1 ≤ σ t')

include hpr in
private theorem lb_step {l l' : Lab} (hl : l ∈ labels i) (ho : ord l l' = true) {k : ℕ}
    (hk : ∀ t : Task (target i), (labels i).getD t d0 = l → k ≤ σ t) :
    ∀ t' : Task (target i), (labels i).getD t' d0 = l' → k + 1 ≤ σ t' := by
  intro t' ht'
  obtain ⟨t, ht⟩ := exists_task hl
  have h1 := hpr t t' (by rw [ht, ht']; exact ho)
  have h2 := hk t ht
  omega

include hpr in
private theorem ub_step {l l' : Lab} (hl' : l' ∈ labels i) (ho : ord l l' = true) {k : ℕ}
    (hk : ∀ t : Task (target i), (labels i).getD t d0 = l' → σ t + k ≤ T i + 1) :
    ∀ t : Task (target i), (labels i).getD t d0 = l → σ t + (k + 1) ≤ T i + 1 := by
  intro t ht
  obtain ⟨t', ht'⟩ := exists_task hl'
  have h1 := hpr t t' (by rw [ht, ht']; exact ho)
  have h2 := hk t' ht'
  omega

include hdl in
private theorem ub_base (l : Lab) :
    ∀ t : Task (target i), (labels i).getD t d0 = l → σ t + 0 ≤ T i + 1 := by
  intro t _
  have := hdl t
  omega

include hpr in
private theorem lb_frame {a : ℕ} (ha : a = 2 ∨ a = 3) (hmem : ∀ j < T i, (a, 0, j) ∈ labels i) :
    ∀ j < T i, ∀ t : Task (target i), (labels i).getD t d0 = (a, 0, j) → j + 1 ≤ σ t := by
  intro j
  induction j with
  | zero =>
    intro _
    exact lb_step hpr (mem_s i) (by rcases ha with rfl | rfl <;> rfl) (k := 0)
      (fun _ _ => Nat.zero_le _)
  | succ j ih =>
    intro hj
    exact lb_step hpr (hmem j (by omega)) (by rcases ha with rfl | rfl <;> simp [ord])
      (ih (by omega))

include hdl hpr in
private theorem ub_frame {a : ℕ} (ha : a = 2 ∨ a = 3) (hmem : ∀ j < T i, (a, 0, j) ∈ labels i) :
    ∀ d j, j + d + 1 = T i → ∀ t : Task (target i), (labels i).getD t d0 = (a, 0, j) →
      σ t + (d + 1) ≤ T i + 1 := by
  intro d
  induction d with
  | zero =>
    intro j hj
    exact ub_step hpr (mem_t i) (by rcases ha with rfl | rfl <;> rfl) (ub_base hdl _)
  | succ d ih =>
    intro j hj
    exact ub_step hpr (hmem (j + 1) (by omega)) (by rcases ha with rfl | rfl <;> simp [ord])
      (ih (j + 1) (by omega))

include hdl hpr in
private theorem slot_frame {a : ℕ} (ha : a = 2 ∨ a = 3) (hmem : ∀ j < T i, (a, 0, j) ∈ labels i)
    {j : ℕ} (hj : j < T i) {t : Task (target i)} (ht : (labels i).getD t d0 = (a, 0, j)) :
    σ t = j + 1 := by
  have h1 := lb_frame hpr ha hmem j hj t ht
  have h2 := ub_frame hdl hpr ha hmem (T i - 1 - j) j (by omega) t ht
  omega

include hpr in
private theorem lb_gtop : ∀ t : Task (target i), (labels i).getD t d0 = (4, 0, 0) → 0 + 1 ≤ σ t :=
  lb_step hpr (mem_s i) rfl (fun _ _ => Nat.zero_le _)

include hpr in
private theorem lb_gad {c : ℕ} (hc : c ≤ nS i) (K : ℕ)
    (hK : K = if c < nS i then 6 * qq i + 1 else 6 * qq i + 2) :
    ∀ j < K, ∀ t : Task (target i), (labels i).getD t d0 = (6, c, j) → j + 2 ≤ σ t := by
  have hmem : ∀ j < K, (6, c, j) ∈ labels i := by
    intro j hj
    rcases lt_or_eq_of_le hc with hc | rfl
    · rw [ite_eq_left hc] at hK; exact mem_gad hc (by omega)
    · rw [ite_eq_right (lt_irrefl _)] at hK; exact mem_fill (by omega)
  intro j
  induction j with
  | zero =>
    intro _
    exact lb_step hpr (mem_gtop i) (by simp [ord]) (lb_gtop hpr)
  | succ j ih =>
    intro hj
    exact lb_step hpr (hmem j (by omega)) (by simp [ord]) (ih (by omega))

include hdl hpr in
private theorem ub_gbot :
    ∀ t : Task (target i), (labels i).getD t d0 = (5, 0, 0) → σ t + (0 + 1) ≤ T i + 1 :=
  ub_step hpr (mem_t i) rfl (ub_base hdl _)

include hdl hpr in
private theorem ub_gad {c : ℕ} (hc : c ≤ nS i) (K : ℕ)
    (hK : K = if c < nS i then 6 * qq i + 1 else 6 * qq i + 2) :
    ∀ d j, j + d + 1 = K → ∀ t : Task (target i), (labels i).getD t d0 = (6, c, j) →
      σ t + (d + 2) ≤ T i + 1 := by
  have hmem : ∀ j < K, (6, c, j) ∈ labels i := by
    intro j hj
    rcases lt_or_eq_of_le hc with hc | rfl
    · rw [ite_eq_left hc] at hK; exact mem_gad hc (by omega)
    · rw [ite_eq_right (lt_irrefl _)] at hK; exact mem_fill (by omega)
  intro d
  induction d with
  | zero =>
    intro j hj
    exact ub_step hpr (mem_gbot i) (by simp [ord]) (ub_gbot hdl hpr)
  | succ d ih =>
    intro j hj
    exact ub_step hpr (hmem (j + 1) (by omega)) (by simp [ord]) (ih (j + 1) (by omega))

include hpr in
private theorem chain_gad {c : ℕ} (hc : c < nS i) :
    ∀ k j, j + k + 1 < 6 * qq i + 1 → ∀ t t' : Task (target i), (labels i).getD t d0 = (6, c, j) →
      (labels i).getD t' d0 = (6, c, j + k + 1) → σ t + (k + 1) ≤ σ t' := by
  intro k
  induction k with
  | zero =>
    intro j _ t t' ht ht'
    exact hpr t t' (by rw [ht, ht']; simp [ord])
  | succ k ih =>
    intro j hj t t' ht ht'
    obtain ⟨t'', ht''⟩ := exists_task (mem_gad hc (j := j + k + 1) (by omega))
    have h1 := ih j (by omega) t t'' ht ht''
    have h2 := hpr t'' t' (by rw [ht'', ht']; simp [ord])
    omega

end Schedule

private theorem load_two {i : Inst} {A : Finset ℕ} (hA : ∀ c ∈ A, c < nS i) :
    (labels i).countP (fun l => decide (slotOf i A l = 2)) = mP i - 2 - qq i + 1 + A.card + 1 := by
  rw [countP_slot, gload_two hA, show 2 - 1 = 2 * 0 + 1 by rfl, wA_odd i (by omega), wB_odd]
  have : capE i 0 = qq i := by simp [capE]
  rw [this]
  have hT : T i = 6 * qq i + 4 := rfl
  split_ifs <;> first | omega | (exfalso; assumption)

private theorem load_last {i : Inst} {A : Finset ℕ} (hA : ∀ c ∈ A, c < nS i) :
    (labels i).countP (fun l => decide (slotOf i A l = 6 * qq i + 3)) =
      1 + (mP i - 2 - (nS i - qq i)) + (nS i - A.card) + 1 := by
  rw [countP_slot, gload_last hA, show 6 * qq i + 3 - 1 = 2 * (3 * qq i) + 2 by omega,
    wB_even i le_rfl]
  rw [show 2 * (3 * qq i) + 2 = 2 * (3 * qq i + 1) by ring, wA_even]
  have : capO i (3 * qq i) = nS i - qq i := by simp [capO]
  rw [this]
  have hT : T i = 6 * qq i + 4 := rfl
  split_ifs <;> first | omega | (exfalso; assumption)

private theorem load_odd {i : Inst} {A : Finset ℕ} (hA : ∀ c ∈ A, c < nS i) {x : ℕ}
    (hx : x < 3 * qq i) :
    (labels i).countP (fun l => decide (slotOf i A l = 2 * x + 3)) =
      1 + (mP i - 2 - (nS i + 1)) + (nS i + (A.filter fun c => x ∈ i.2.getD c []).card) + 1 := by
  rw [countP_slot, gload_odd hA hx, show 2 * x + 3 - 1 = 2 * x + 2 by omega,
    wB_even i (by omega), capO_lt i hx, show 2 * x + 2 = 2 * (x + 1) by ring, wA_even]
  have hT : T i = 6 * qq i + 4 := rfl
  split_ifs <;> first | omega | (exfalso; assumption)

private theorem load_even {i : Inst} {A : Finset ℕ} {x : ℕ} (hx : x < 3 * qq i) :
    (labels i).countP (fun l => decide (slotOf i A l = 2 * x + 4)) =
      (mP i - 2 - (nS i + deg i x - 1)) + 1 +
        (nS i + ((Finset.range (nS i)).filter fun c => c ∉ A ∧ x ∈ i.2.getD c []).card) + 1 := by
  rw [countP_slot, gload_even hx, show 2 * x + 4 - 1 = 2 * (x + 1) + 1 by omega,
    wA_odd i (by omega), wB_odd]
  have hce : capE i (x + 1) = nS i + deg i x - 1 := by
    unfold capE
    rw [ite_eq_right (Nat.succ_ne_zero x), Nat.add_sub_cancel]
  rw [hce]
  have hT : T i = 6 * qq i + 4 := rfl
  split_ifs <;> first | omega | (exfalso; assumption)

private theorem label_eq {l : Lab} {a b c : ℕ} (h1 : l.1 = a) (h2 : l.2.1 = b) (h3 : l.2.2 = c) :
    l = (a, b, c) := by
  obtain ⟨x, y, z⟩ := l
  simp_all

private theorem cover_of_feasible {i : Inst}
    (h : PrecedenceConstrainedSchedulingFeasible (target i)) : ∃ A, Cover i A := by
  classical
  obtain ⟨σ, hcap, hdl', hpr'⟩ := h
  have hdl : ∀ t : Task (target i), σ t + 1 ≤ T i + 2 := fun t => by
    have := hdl' t
    rwa [taskLength_target] at this
  have hpr : ∀ t t' : Task (target i), ord ((labels i).getD t d0) ((labels i).getD t' d0) = true →
      σ t + 1 ≤ σ t' := fun t t' h => by
    have := hpr' t t' ((prec_target i t t').mpr h)
    rwa [taskLength_target] at this
  by_cases hq0 : qq i = 0
  · exact ⟨∅, by simp, by simp [hq0], fun x hx => by omega⟩
  have hqN := qq_le i
  have hT : T i = 6 * qq i + 4 := rfl
  have hm : mP i = 2 * nS i + qq i + 4 := rfl
  -- The capacity, through the labels of the tasks at a slot.
  have hcount : ∀ (u : ℕ) (p : Lab → Bool),
      (∀ t : Task (target i), p ((labels i).getD t d0) = true → σ t = u) →
      (labels i).countP p ≤ mP i := by
    intro u p hp
    rw [← card_tasks]
    refine le_trans (Finset.card_le_card ?_) (hcap u)
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have := hp t ht
    simp only [running, taskLength_target, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  -- The forced slots of the frame and the filler, and the window of each gadget task.
  have hA : ∀ j < T i, ∀ t : Task (target i), (labels i).getD t d0 = (2, 0, j) → σ t = j + 1 :=
    fun j hj t ht => slot_frame hdl hpr (Or.inl rfl) (fun j hj => mem_A hj) hj ht
  have hB : ∀ j < T i, ∀ t : Task (target i), (labels i).getD t d0 = (3, 0, j) → σ t = j + 1 :=
    fun j hj t ht => slot_frame hdl hpr (Or.inr rfl) (fun j hj => mem_B hj) hj ht
  have hF : ∀ j < 6 * qq i + 2, ∀ t : Task (target i), (labels i).getD t d0 = (6, nS i, j) →
      σ t = j + 2 := by
    intro j hj t ht
    have h1 := lb_gad hpr (le_refl _) (6 * qq i + 2) (by simp) j hj t ht
    have h2 := ub_gad hdl hpr (le_refl _) (6 * qq i + 2) (by simp) (6 * qq i + 1 - j) j
      (by omega) t ht
    omega
  have hG : ∀ c < nS i, ∀ j < 6 * qq i + 1, ∀ t : Task (target i),
      (labels i).getD t d0 = (6, c, j) → j + 2 ≤ σ t ∧ σ t ≤ j + 3 := by
    intro c hc j hj t ht
    have h1 := lb_gad hpr hc.le (6 * qq i + 1) (by simp [hc]) j hj t ht
    have h2 := ub_gad hdl hpr hc.le (6 * qq i + 1) (by simp [hc]) (6 * qq i - j) j (by omega) t ht
    omega
  -- The first and the last task of each gadget.
  have ex0 : ∀ c, c < nS i → ∃ t : Task (target i), (labels i).getD t d0 = (6, c, 2 * 0) :=
    fun c hc => exists_task (mem_gad hc (by omega))
  have exe : ∀ c, c < nS i → ∃ t : Task (target i),
      (labels i).getD t d0 = (6, c, 2 * (3 * qq i)) :=
    fun c hc => exists_task (mem_gad hc (by omega))
  have : Nonempty (Task (target i)) := ⟨(exists_task (mem_s i)).choose⟩
  choose! x0 hx0 using ex0
  choose! xe hxe using exe
  set S0 := (Finset.range (nS i)).filter fun c => σ (x0 c) = 2 with hS0
  set E := (Finset.range (nS i)).filter fun c => σ (xe c) = T i - 1 with hE
  have hS0lt : ∀ c ∈ S0, c < nS i := fun c hc => Finset.mem_range.mp (Finset.mem_filter.mp hc).1
  have hElt : ∀ c ∈ E, c < nS i := fun c hc => Finset.mem_range.mp (Finset.mem_filter.mp hc).1
  -- Every task has a label of the list.
  have hlab : ∀ t : Task (target i), (labels i).getD t d0 ∈ labels i :=
    fun t => getD_mem (lt_labels i t)
  -- The count at slot `2`.
  have hc2 : S0.card ≤ qq i := by
    have h := hcount 2 (fun l => decide (slotOf i S0 l = 2)) (by
      intro t ht
      rw [decide_eq_true_eq] at ht
      have hl := hlab t
      generalize hL : (labels i).getD t d0 = L at ht hl
      obtain ⟨a, b, c⟩ := L
      rcases mem_labels hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc⟩ | ⟨rfl, hb, hc⟩ | ⟨rfl, rfl, hc⟩
      · simp [slotOf] at ht
      · simp [slotOf] at ht
        omega
      · simp [slotOf] at ht
      · simp [slotOf] at ht
        omega
      · simp [slotOf] at ht
        rw [hA c hc t hL]
        omega
      · simp [slotOf] at ht
        rw [hB c hc t hL]
        omega
      · replace ht : c + 2 + sh i S0 b = 2 := by simpa [slotOf] using ht
        have hsh := sh_of_lt S0 hb
        have hc0 : c = 0 := by split_ifs at hsh <;> omega
        have hbS : b ∈ S0 := by
          by_contra hn
          rw [ite_eq_right hn] at hsh
          omega
        subst hc0
        rw [unique_gad hb (k := 0) (by omega) hL (hx0 b hb)]
        exact (Finset.mem_filter.mp hbS).2
      · simp [slotOf, sh] at ht
        rw [hF c hc t hL]
        omega)
    rw [load_two hS0lt] at h
    have := capE_le i 0
    simp only [capE, ↓reduceIte] at this
    omega
  -- The count at slot `T - 1`.
  set A' := (Finset.range (nS i)).filter fun c => c ∉ E with hA'
  have hA'lt : ∀ c ∈ A', c < nS i := fun c hc => Finset.mem_range.mp (Finset.mem_filter.mp hc).1
  have hA'card : A'.card = nS i - E.card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range (nS i)) (fun c => c ∈ E)
    have hEe : ((Finset.range (nS i)).filter fun c => c ∈ E) = E := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun h => ⟨hElt c h, h⟩⟩
    rw [hEe, Finset.card_range] at h
    have : A'.card = ((Finset.range (nS i)).filter fun c => ¬c ∈ E).card := rfl
    omega
  have hcE : E.card ≤ nS i - qq i := by
    have h := hcount (6 * qq i + 3) (fun l => decide (slotOf i A' l = 6 * qq i + 3)) (by
      intro t ht
      rw [decide_eq_true_eq] at ht
      have hl := hlab t
      generalize hL : (labels i).getD t d0 = L at ht hl
      obtain ⟨a, b, c⟩ := L
      rcases mem_labels hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc⟩ | ⟨rfl, hb, hc⟩ | ⟨rfl, rfl, hc⟩
      · simp [slotOf] at ht
      · simp [slotOf, T] at ht
      · simp [slotOf] at ht
      · simp [slotOf, T] at ht
      · simp [slotOf] at ht
        rw [hA c hc t hL]
        omega
      · simp [slotOf] at ht
        rw [hB c hc t hL]
        omega
      · replace ht : c + 2 + sh i A' b = 6 * qq i + 3 := by simpa [slotOf] using ht
        have hsh := sh_of_lt A' hb
        have hbE : b ∈ E := by
          by_contra hn
          have : b ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, hn⟩
          rw [ite_eq_left this] at hsh
          omega
        have hc6 : c = 2 * (3 * qq i) := by
          split_ifs at hsh <;> omega
        subst hc6
        rw [unique_gad hb (by omega) hL (hxe b hb)]
        exact (Finset.mem_filter.mp hbE).2
      · simp [slotOf, sh] at ht
        rw [hF c hc t hL]
        omega)
    rw [load_last hA'lt, hA'card] at h
    have hEle : E.card ≤ nS i := by
      calc E.card ≤ (Finset.range (nS i)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = nS i := Finset.card_range _
    have := capO_le i (3 * qq i)
    simp only [capO, lt_irrefl, ↓reduceIte] at this
    omega
  -- The gadgets that do not start at slot `2` end at slot `T - 1`.
  have hcons : ∀ c < nS i, c ∉ S0 → c ∈ E := by
    intro c hc hcS
    have h0 := hG c hc 0 (by omega) (x0 c) (hx0 c hc)
    have h0' : σ (x0 c) = 3 := by
      have : ¬σ (x0 c) = 2 := fun h => hcS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, h⟩)
      omega
    have hch := chain_gad hpr hc (6 * qq i - 1) 0 (by omega) (x0 c) (xe c) (hx0 c hc)
      (by rw [hxe c hc, show 0 + (6 * qq i - 1) + 1 = 2 * (3 * qq i) by omega])
    have he := hG c hc (2 * (3 * qq i)) (by omega) (xe c) (hxe c hc)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, by omega⟩
  have hsub : ((Finset.range (nS i)).filter fun c => c ∉ S0) ⊆ E := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
    exact hcons c (Finset.mem_range.mp hc1) hc2
  have hcompl : ((Finset.range (nS i)).filter fun c => c ∉ S0).card = nS i - S0.card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range (nS i)) (fun c => c ∈ S0)
    have hSe : ((Finset.range (nS i)).filter fun c => c ∈ S0) = S0 := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun h => ⟨hS0lt c h, h⟩⟩
    rw [hSe, Finset.card_range] at h
    omega
  have hle := Finset.card_le_card hsub
  have hS0card : S0.card = qq i := by omega
  have hEeq : E = (Finset.range (nS i)).filter fun c => c ∉ S0 :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- Every task runs at the slot of the cover `S0`.
  have hsched : ∀ t : Task (target i), σ t = slotOf i S0 ((labels i).getD t d0) := by
    intro t
    have hl := hlab t
    generalize hL : (labels i).getD t d0 = L at hl
    obtain ⟨a, b, c⟩ := L
    rcases mem_labels hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc⟩ | ⟨rfl, hb, hc⟩ | ⟨rfl, rfl, hc⟩
    · obtain ⟨t', ht'⟩ := exists_task (mem_A (i := i) (j := 0) (by omega))
      have h1 := hpr t t' (by rw [hL, ht']; rfl)
      rw [hA 0 (by omega) t' ht'] at h1
      simp only [slotOf, ↓reduceIte]
      omega
    · obtain ⟨t', ht'⟩ := exists_task (mem_A (i := i) (j := T i - 1) (by omega))
      have h1 := hpr t' t (by rw [hL, ht']; rfl)
      rw [hA (T i - 1) (by omega) t' ht'] at h1
      have h2 := hdl t
      simp only [slotOf]
      simp
      omega
    · obtain ⟨t', ht'⟩ := exists_task (mem_fill (i := i) (j := 0) (by omega))
      have h1 := hpr t t' (by rw [hL, ht']; rfl)
      rw [hF 0 (by omega) t' ht'] at h1
      have h2 := lb_gtop hpr t hL
      simp only [slotOf]
      simp
      omega
    · obtain ⟨t', ht'⟩ := exists_task (mem_fill (i := i) (j := 6 * qq i + 1) (by omega))
      have h1 := hpr t' t (by rw [hL, ht']; rfl)
      rw [hF (6 * qq i + 1) (by omega) t' ht'] at h1
      have h2 := ub_gbot hdl hpr t hL
      simp only [slotOf]
      simp
      omega
    · rw [hA c hc t hL]
      simp [slotOf]
    · rw [hB c hc t hL]
      simp [slotOf]
    · have hsh := sh_of_lt S0 hb
      have hw := hG b hb c hc t hL
      simp only [slotOf]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, or_self]
      rw [hsh]
      by_cases hbS : b ∈ S0
      · rw [ite_eq_left hbS]
        have hbE : b ∉ E := by
          rw [hEeq]
          simp [hbS]
        have he := hG b hb (2 * (3 * qq i)) (by omega) (xe b) (hxe b hb)
        have he' : σ (xe b) = 6 * qq i + 2 := by
          have : ¬σ (xe b) = T i - 1 :=
            fun h => hbE (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, h⟩)
          omega
        by_cases hc6 : c = 2 * (3 * qq i)
        · subst hc6
          rw [unique_gad hb (by omega) hL (hxe b hb), he']
          omega
        · have hch := chain_gad hpr hb (6 * qq i - c - 1) c (by omega) t (xe b) hL
            (by rw [hxe b hb, show c + (6 * qq i - c - 1) + 1 = 2 * (3 * qq i) by omega])
          omega
      · rw [ite_eq_right hbS]
        have h0 := hG b hb 0 (by omega) (x0 b) (hx0 b hb)
        have h0' : σ (x0 b) = 3 := by
          have : ¬σ (x0 b) = 2 := fun h => hbS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, h⟩)
          omega
        by_cases hc0 : c = 0
        · subst hc0
          rw [unique_gad hb (k := 0) (by omega) hL (hx0 b hb), h0']
        · have hch := chain_gad hpr hb (c - 1) 0 (by omega) (x0 b) t (hx0 b hb)
            (by rw [hL, show 0 + (c - 1) + 1 = c by omega])
          omega
    · rw [hF c hc t hL]
      simp [slotOf, sh]
  -- The element counts.
  refine ⟨S0, hS0lt, hS0card, fun x hx => ?_⟩
  have h1 := hcount (2 * x + 3) (fun l => decide (slotOf i S0 l = 2 * x + 3)) (fun t ht => by
    rw [hsched t]
    exact of_decide_eq_true ht)
  have h2 := hcount (2 * x + 4) (fun l => decide (slotOf i S0 l = 2 * x + 4)) (fun t ht => by
    rw [hsched t]
    exact of_decide_eq_true ht)
  rw [load_odd hS0lt hx] at h1
  rw [load_even hx] at h2
  have hsplit := deg_split hS0lt x
  have hc1 := capO_le i x
  rw [capO_lt i hx] at hc1
  have hc2 := capE_le i (x + 1)
  have hce : capE i (x + 1) = nS i + deg i x - 1 := by
    unfold capE
    rw [ite_eq_right (Nat.succ_ne_zero x), Nat.add_sub_cancel]
  rw [hce] at hc2
  omega

private theorem x3c_iff_cover {i : Inst} (hw : ExactCoverBy3Sets.WellFormed i) :
    ExactCoverBy3Sets.ExactCoverBy3SetsFeasible i ↔ i.1 ≤ nS i ∧ ∃ A, Cover i A := by
  classical
  obtain ⟨q, S⟩ := i
  simp only [ExactCoverBy3Sets.WellFormed] at hw
  simp only [ExactCoverBy3Sets.ExactCoverBy3SetsFeasible, Cover, nS, qq]
  have hmemS (c : ℕ) (hc : c < S.length) : S.getD c [] ∈ S := by
    rw [List.getD_eq_getElem _ _ hc]
    exact List.getElem_mem hc
  constructor
  · rintro ⟨sub, hsub, hcov⟩
    -- The first occurrence of each set of `sub`.
    set A := (Finset.range S.length).filter fun c =>
      S.getD c [] ∈ sub ∧ ∀ c' < c, S.getD c' [] ≠ S.getD c [] with hAdef
    have hAlt (c : ℕ) (hc : c ∈ A) : c < S.length := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
    have key : ∀ x < 3 * q, (A.filter fun c => x ∈ S.getD c []).card = 1 := by
      intro x hx
      obtain ⟨s, ⟨hs, hxs⟩, hu⟩ := hcov x hx
      have hex : ∃ c, c < S.length ∧ S.getD c [] = s := by
        obtain ⟨c, hc, h⟩ := List.mem_iff_getElem.mp (hsub.subset hs)
        exact ⟨c, hc, by rw [List.getD_eq_getElem _ _ hc, h]⟩
      have hc1 := Nat.find_spec hex
      have hmin : ∀ c' < Nat.find hex, ¬(c' < S.length ∧ S.getD c' [] = s) :=
        fun c' h => Nat.find_min hex h
      rw [Finset.card_eq_one]
      refine ⟨Nat.find hex, ?_⟩
      ext c
      simp only [hAdef, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hc, hcs, hfirst⟩, hxc⟩
        have hcs' : S.getD c [] = s := hu _ ⟨hcs, hxc⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hmin c h ⟨hc, hcs'⟩
        · exact hfirst _ h (hc1.2.trans hcs'.symm)
      · rintro rfl
        refine ⟨⟨hc1.1, by rw [hc1.2]; exact hs, fun c' hc' heq =>
          hmin c' hc' ⟨by omega, heq.trans hc1.2⟩⟩, by rw [hc1.2]; exact hxs⟩
    have h3 : ∀ c ∈ A, (S.getD c []).toFinset.card = 3 := by
      intro c hc
      obtain ⟨hl, hn, -⟩ := hw _ (hmemS c (hAlt c hc))
      rw [List.toFinset_card_of_nodup hn, hl]
    have hunion : A.biUnion (fun c => (S.getD c []).toFinset) = Finset.range (3 * q) := by
      ext x
      simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_range]
      constructor
      · rintro ⟨c, hc, hx⟩
        exact (hw _ (hmemS c (hAlt c hc))).2.2 x hx
      · intro hx
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (key x hx)
        have : c ∈ A.filter fun c => x ∈ S.getD c [] := by
          rw [hc]
          exact Finset.mem_singleton_self c
        exact ⟨c, (Finset.mem_filter.mp this).1, (Finset.mem_filter.mp this).2⟩
    have hdisj : ∀ c ∈ A, ∀ c' ∈ A, c ≠ c' →
        Disjoint (S.getD c []).toFinset (S.getD c' []).toFinset := by
      intro c hc c' hc' hne
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [List.mem_toFinset] at hx hx'
      have hx3 : x < 3 * q := (hw _ (hmemS c (hAlt c hc))).2.2 x hx
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (key x hx3)
      have h1 : c ∈ A.filter fun c => x ∈ S.getD c [] := Finset.mem_filter.mpr ⟨hc, hx⟩
      have h2 : c' ∈ A.filter fun c => x ∈ S.getD c [] := Finset.mem_filter.mpr ⟨hc', hx'⟩
      rw [hd, Finset.mem_singleton] at h1 h2
      exact hne (h1.trans h2.symm)
    have hcard : A.card = q := by
      have h := Finset.card_biUnion hdisj
      rw [hunion, Finset.card_range, Finset.sum_const_nat h3] at h
      omega
    have hqN : q ≤ S.length := by
      rw [← hcard]
      calc A.card ≤ (Finset.range S.length).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = S.length := Finset.card_range _
    refine ⟨hqN, A, hAlt, by rw [min_eq_left hqN, hcard], ?_⟩
    rw [min_eq_left hqN]
    exact key
  · rintro ⟨hqN, A, hA1, -, hA3⟩
    rw [min_eq_left hqN] at hA3
    refine ⟨(S.zipIdx.filter fun p => decide (p.2 ∈ A)).map Prod.fst, ?_, fun x hx => ?_⟩
    · have h := (List.filter_sublist (p := fun p : List ℕ × ℕ => decide (p.2 ∈ A))
        (l := S.zipIdx)).map Prod.fst
      rwa [List.zipIdx_map_fst] at h
    · obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp (hA3 x hx)
      have h0 : c0 ∈ A.filter fun c => x ∈ S.getD c [] := by
        rw [hc0]
        exact Finset.mem_singleton_self _
      obtain ⟨h0A, h0x⟩ := Finset.mem_filter.mp h0
      have hc0lt := hA1 c0 h0A
      refine ⟨S.getD c0 [], ⟨?_, h0x⟩, ?_⟩
      · refine List.mem_map.mpr ⟨(S.getD c0 [], c0),
          List.mem_filter.mpr ⟨?_, by simpa using h0A⟩, rfl⟩
        rw [List.mem_zipIdx_iff_getElem?, List.getD_eq_getElem _ _ hc0lt]
        simp [hc0lt]
      · rintro s ⟨hs, hxs⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
        obtain ⟨hpz, hpA⟩ := List.mem_filter.mp hp
        obtain ⟨hplt, hpeq⟩ := List.mem_zipIdx' hpz
        have hp1 : p.1 = S.getD p.2 [] := by rw [List.getD_eq_getElem _ _ hplt]; exact hpeq
        have : p.2 ∈ A.filter fun c => x ∈ S.getD c [] :=
          Finset.mem_filter.mpr ⟨by simpa using hpA, hp1 ▸ hxs⟩
        rw [hc0, Finset.mem_singleton] at this
        rw [hp1, this]

/-! ### The reduction -/

-- An instance with no processors, malformed.
private def junk : PrecedenceConstrainedSchedulingInstance := ([], 0, [], 0)

-- The repeated entries of a list, one for each pair of equal entries.
private def dups (s : List ℕ) : List ℕ :=
  s.zipIdx.flatMap fun p => s.zipIdx.flatMap fun r =>
    if decide (p.2 < r.2) && decide (p.1 = r.1) then [0] else []

-- The test that a set is three distinct elements below `3q`.
private def goodSet (q : ℕ) (s : List ℕ) : Bool :=
  decide (s.length = 3) && decide ((s.filter fun x => decide (3 * q ≤ x)).length = 0) &&
    decide ((dups s).length = 0)

-- The test that the instance is well formed and has at least `q` sets.
private def okb (i : Inst) : Bool :=
  decide ((i.2.filter fun s => !goodSet i.1 s).length = 0) && decide (i.1 ≤ nS i)

private theorem dups_nil_iff (s : List ℕ) : dups s = [] ↔ s.Nodup := by
  rw [dups, List.flatMap_eq_nil_iff, List.nodup_iff_pairwise_ne,
    List.pairwise_iff_getElem]
  constructor
  · intro h a b ha hb hab heq
    have := h (s[a], a) (List.mem_zipIdx_iff_getElem?.mpr (by simp [ha]))
    rw [List.flatMap_eq_nil_iff] at this
    have := this (s[b], b) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hb]))
    simp [hab, heq] at this
  · intro h p hp
    rw [List.flatMap_eq_nil_iff]
    intro r hr
    obtain ⟨hp1, hp2⟩ := List.mem_zipIdx' hp
    obtain ⟨hr1, hr2⟩ := List.mem_zipIdx' hr
    by_cases hlt : p.2 < r.2
    · have := h p.2 r.2 hp1 hr1 hlt
      rw [← hp2, ← hr2] at this
      simp [hlt, this]
    · simp [hlt]

private theorem goodSet_iff (q : ℕ) (s : List ℕ) :
    goodSet q s = true ↔ s.length = 3 ∧ s.Nodup ∧ ∀ x ∈ s, x < 3 * q := by
  simp only [goodSet, Bool.and_eq_true, decide_eq_true_eq, List.length_eq_zero_iff,
    List.filter_eq_nil_iff, decide_eq_true_eq, not_le, dups_nil_iff]
  tauto

private theorem okb_iff (i : Inst) :
    okb i = true ↔ ExactCoverBy3Sets.WellFormed i ∧ i.1 ≤ nS i := by
  simp only [okb, Bool.and_eq_true, decide_eq_true_eq, List.length_eq_zero_iff,
    List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false, ExactCoverBy3Sets.WellFormed]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun s hs => (goodSet_iff _ _).mp (by simpa using h1 s hs), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun s hs => by simpa using (goodSet_iff _ _).mpr (h1 s hs), h2⟩

private def reduceInst (i : Inst) : PrecedenceConstrainedSchedulingInstance :=
  if okb i then target i else junk

private theorem junk_not_wellFormed : ¬ WellFormed junk := fun h => lt_irrefl 0 h.1.2.1

open Classical in
private theorem reduceInst_correct (i : Inst) :
    decide (ExactCoverBy3Sets.WellFormed i ∧ ExactCoverBy3Sets.ExactCoverBy3SetsFeasible i) =
      decide (WellFormed (reduceInst i) ∧
        PrecedenceConstrainedSchedulingFeasible (reduceInst i)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  unfold reduceInst
  by_cases hok : okb i = true
  · obtain ⟨hw, hq⟩ := (okb_iff i).mp hok
    simp only [hok, ↓reduceIte]
    rw [x3c_iff_cover hw]
    constructor
    · rintro ⟨-, -, A, hA⟩
      exact ⟨target_wellFormed i, feasible_of_cover hA⟩
    · rintro ⟨-, hf⟩
      exact ⟨hw, hq, cover_of_feasible hf⟩
  · simp only [hok, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun ⟨hw, hf⟩ => absurd ((okb_iff i).mpr ⟨hw, ((x3c_iff_cover hw).mp hf).1⟩) hok,
      fun h => absurd h.1 junk_not_wellFormed⟩

/-! ### Polynomial time -/

section Poly

open BitstringEncoding Cslib.Complexity.PolynomialEncoding

private theorem pLt {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw (fun a => decide (f a < g a)) :=
  (hf.pair hg).comp PolyRaw.natLt

private theorem pEq {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw (fun a => decide (f a = g a)) :=
  (hf.pair hg).comp PolyRaw.natEq

private theorem pAnd {α : Type} [BitstringEncoding α] {p q : α → Bool} (hp : PolyRaw p)
    (hq : PolyRaw q) : PolyRaw (fun a => p a && q a) :=
  PolyRaw.boolOp (· && ·) hp hq

private theorem pOr {α : Type} [BitstringEncoding α] {p q : α → Bool} (hp : PolyRaw p)
    (hq : PolyRaw q) : PolyRaw (fun a => p a || q a) :=
  PolyRaw.boolOp (· || ·) hp hq

private theorem pNot {α : Type} [BitstringEncoding α] {p : α → Bool} (hp : PolyRaw p) :
    PolyRaw (fun a => !p a) :=
  PolyRaw.boolOp (fun x _ => !x) hp hp

private theorem pLe {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw (fun a => decide (f a ≤ g a)) :=
  (pNot (pLt hg hf)).congr fun a => by simp only [← decide_not, Nat.not_lt]

private theorem pMod2 {α : Type} [BitstringEncoding α] {f : α → ℕ} (hf : PolyRaw f) :
    PolyRaw (fun a => f a % 2) :=
  (PolyRaw.natSub hf (PolyRaw.natMul (PolyRaw.natDiv hf (PolyRaw.const 2)) (PolyRaw.const 2))).congr
    fun a => by omega

-- The number of elements of a list with a property.
private theorem pCount {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]
    {s : α → List δ} {p : α → δ → Bool} (hs : PolyRaw s)
    (hp : PolyRaw fun x : α × δ => p x.1 x.2) :
    PolyRaw (fun a => ((s a).filter (p a)).length) := by
  have h := PolyRaw.listFlatMap (h := s) (f := fun a d => if p a d then [d] else []) hs
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)
  refine (h.comp PolyRaw.length).congr fun a => ?_
  congr 1
  induction (s a) with
  | nil => rfl
  | cons d l ih => by_cases hd : p a d <;> simp [hd, ih]

private theorem pMem {α : Type} [BitstringEncoding α] {x : α → ℕ} {s : α → List ℕ}
    (hx : PolyRaw x) (hs : PolyRaw s) : PolyRaw (fun a => decide (x a ∈ s a)) := by
  have h := pCount (p := fun a y => decide (y = x a)) hs (pEq PolyRaw.snd (PolyRaw.fst.comp hx))
  refine (pLt (PolyRaw.const 0) h).congr fun a => ?_
  simp [List.length_pos_iff_exists_mem]

private theorem len_fst_le' {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (p : α × β) :
    (bitEncode p.1).length ≤ (bitEncode p).length := by
  rw [PolyRaw.encode_prod p, List.length_append, length_delimit]
  omega

private theorem nS_le_len (i : Inst) : nS i ≤ (bitEncode i).length := by
  have h1 := PolyRaw.length_le_encode_list i.2
  have h2 : (bitEncode i).length = 2 * (bitEncode i.1).length + 1 + (bitEncode i.2).length := by
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  simp only [nS]
  omega

private theorem p_nS : PolyRaw nS := (PolyRaw.snd.comp PolyRaw.length).congr fun _ => rfl

private theorem p_qq : PolyRaw qq :=
  (PolyRaw.ite (pLt PolyRaw.fst p_nS) PolyRaw.fst p_nS).congr fun i => by
    simp only [qq, nS]
    by_cases h : i.1 < i.2.length
    · simp [h]
      omega
    · simp [h]
      omega

private theorem p_T : PolyRaw T :=
  (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 6) p_qq) (PolyRaw.const 4)).congr fun _ => rfl

private theorem p_mP : PolyRaw mP :=
  (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) p_nS) p_qq)
    (PolyRaw.const 4)).congr fun _ => rfl

private theorem p_deg : PolyRaw (fun p : Inst × ℕ => deg p.1 p.2) :=
  (pCount (s := fun p : Inst × ℕ => p.1.2) (p := fun p s => decide (p.2 ∈ s))
    (PolyRaw.fst.comp PolyRaw.snd) (pMem (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd)).congr
    fun _ => rfl

private theorem p_capE : PolyRaw (fun p : Inst × ℕ => capE p.1 p.2) :=
  (PolyRaw.ite (pEq PolyRaw.snd (PolyRaw.const 0)) (PolyRaw.fst.comp p_qq)
    (PolyRaw.natSub (PolyRaw.natAdd (PolyRaw.fst.comp p_nS)
      ((PolyRaw.pair PolyRaw.fst (PolyRaw.natSub PolyRaw.snd (PolyRaw.const 1))).comp p_deg))
      (PolyRaw.const 1))).congr fun p => by
    simp only [capE, decide_eq_true_eq]

private theorem p_capO : PolyRaw (fun p : Inst × ℕ => capO p.1 p.2) :=
  (PolyRaw.ite (pLt PolyRaw.snd (PolyRaw.natMul (PolyRaw.const 3) (PolyRaw.fst.comp p_qq)))
    (PolyRaw.natAdd (PolyRaw.fst.comp p_nS) (PolyRaw.const 1))
    (PolyRaw.natSub (PolyRaw.fst.comp p_nS) (PolyRaw.fst.comp p_qq))).congr fun p => by
    simp only [capO, decide_eq_true_eq]

private theorem p_wA : PolyRaw (fun p : Inst × ℕ => wA p.1 p.2) := by
  have hc := pAnd (pEq (pMod2 PolyRaw.snd) (PolyRaw.const 1))
    (pLe PolyRaw.snd (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 6) (PolyRaw.fst.comp p_qq))
      (PolyRaw.const 1)))
  refine (PolyRaw.ite hc (PolyRaw.natSub (PolyRaw.natSub (PolyRaw.fst.comp p_mP) (PolyRaw.const 2))
    ((PolyRaw.pair PolyRaw.fst (PolyRaw.natDiv PolyRaw.snd (PolyRaw.const 2))).comp p_capE))
    (PolyRaw.const 1)).congr fun p => ?_
  simp only [wA, Bool.and_eq_true, decide_eq_true_eq]

private theorem p_wB : PolyRaw (fun p : Inst × ℕ => wB p.1 p.2) := by
  have hc := pAnd (pAnd (pEq (pMod2 PolyRaw.snd) (PolyRaw.const 0))
    (pLe (PolyRaw.const 2) PolyRaw.snd))
    (pLe PolyRaw.snd (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 6) (PolyRaw.fst.comp p_qq))
      (PolyRaw.const 2)))
  refine (PolyRaw.ite hc (PolyRaw.natSub (PolyRaw.natSub (PolyRaw.fst.comp p_mP) (PolyRaw.const 2))
    ((PolyRaw.pair PolyRaw.fst (PolyRaw.natSub (PolyRaw.natDiv PolyRaw.snd (PolyRaw.const 2))
      (PolyRaw.const 1))).comp p_capO))
    (PolyRaw.const 1)).congr fun p => ?_
  simp only [wB, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem p_wG : PolyRaw (fun p : ℕ × List ℕ × ℕ => wG p.1 p.2.1 p.2.2) := by
  have hj : PolyRaw (fun p : ℕ × List ℕ × ℕ => p.2.2) := PolyRaw.snd_snd
  have hc := pAnd (pAnd (pEq (pMod2 hj) (PolyRaw.const 1))
    (pLt hj (PolyRaw.natMul (PolyRaw.const 6) PolyRaw.fst)))
    (pMem (PolyRaw.natDiv hj (PolyRaw.const 2)) PolyRaw.snd_fst)
  refine (PolyRaw.ite hc (PolyRaw.const 2) (PolyRaw.const 1)).congr fun p => ?_
  simp only [wG, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem p_rep {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {k : α → ℕ}
    {v : α → β} (hk : PolyRaw k) (hv : PolyRaw v) (r : Polynomial ℕ)
    (hr : ∀ a, k a ≤ r.eval (bitEncode a).length) :
    PolyRaw (fun a => List.replicate (k a) (v a)) :=
  (PolyRaw.listMap (h := fun a => List.range (k a)) (f := fun a _ => v a) (PolyRaw.range hk r hr)
    (PolyRaw.fst.comp hv)).congr fun a => by simp [List.map_const']

private theorem wA_le (i : Inst) (j : ℕ) : wA i j ≤ mP i := by
  unfold wA mP
  split_ifs <;> omega

private theorem wB_le (i : Inst) (j : ℕ) : wB i j ≤ mP i := by
  unfold wB mP
  split_ifs <;> omega

private theorem wG_le (q : ℕ) (s : List ℕ) (j : ℕ) : wG q s j ≤ 2 := by
  unfold wG
  split_ifs <;> omega

private theorem mP_le (i : Inst) : mP i ≤ 3 * (bitEncode i).length + 4 := by
  have := nS_le_len i
  have := qq_le i
  unfold mP
  omega

private theorem qq_le_len (i : Inst) : qq i ≤ (bitEncode i).length := (qq_le i).trans (nS_le_len i)

private theorem eval_lin (a b n : ℕ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℕ).eval n = a * n + b := by
  simp

private theorem p_labA : PolyRaw labA := by
  have hr := PolyRaw.range p_T (Polynomial.C 6 * Polynomial.X + Polynomial.C 4) (fun i => by
    have := qq_le_len i
    rw [eval_lin]
    unfold T
    omega)
  have hf : PolyRaw (fun p : Inst × ℕ => List.replicate (wA p.1 p.2) ((2, 0, p.2) : Lab)) :=
    p_rep p_wA (PolyRaw.pair (PolyRaw.const 2) (PolyRaw.pair (PolyRaw.const 0) PolyRaw.snd))
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 4) (fun p => by
        have h1 := wA_le p.1 p.2
        have h2 := mP_le p.1
        have h3 := len_fst_le' p
        rw [eval_lin]
        omega)
  exact (PolyRaw.listFlatMap hr hf).congr fun i => rfl

private theorem p_labB : PolyRaw labB := by
  have hr := PolyRaw.range p_T (Polynomial.C 6 * Polynomial.X + Polynomial.C 4) (fun i => by
    have := qq_le_len i
    rw [eval_lin]
    unfold T
    omega)
  have hf : PolyRaw (fun p : Inst × ℕ => List.replicate (wB p.1 p.2) ((3, 0, p.2) : Lab)) :=
    p_rep p_wB (PolyRaw.pair (PolyRaw.const 3) (PolyRaw.pair (PolyRaw.const 0) PolyRaw.snd))
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 4) (fun p => by
        have h1 := wB_le p.1 p.2
        have h2 := mP_le p.1
        have h3 := len_fst_le' p
        rw [eval_lin]
        omega)
  exact (PolyRaw.listFlatMap hr hf).congr fun i => rfl

private theorem p_labGads :
    PolyRaw (fun i : Inst => i.2.zipIdx.flatMap fun p => labGad (qq i) p.1 p.2) := by
  refine PolyRaw.listFlatMapIdx (h := fun i : Inst => i.2) (f := fun i p => labGad (qq i) p.1 p.2)
    PolyRaw.snd ?_
  have hr : PolyRaw (fun x : Inst × (List ℕ × ℕ) => List.range (6 * qq x.1 + 1)) :=
    PolyRaw.range (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 6) (PolyRaw.fst.comp p_qq))
      (PolyRaw.const 1)) (Polynomial.C 6 * Polynomial.X + Polynomial.C 1) (fun x => by
        have := qq_le_len x.1
        have := len_fst_le' x
        rw [eval_lin]
        omega)
  have hy1 : PolyRaw (fun y : (Inst × (List ℕ × ℕ)) × ℕ => qq y.1.1) :=
    (PolyRaw.fst.comp PolyRaw.fst).comp p_qq
  have hy2 : PolyRaw (fun y : (Inst × (List ℕ × ℕ)) × ℕ => y.1.2.1) :=
    PolyRaw.fst.comp PolyRaw.snd_fst
  have hy3 : PolyRaw (fun y : (Inst × (List ℕ × ℕ)) × ℕ => y.1.2.2) :=
    PolyRaw.fst.comp PolyRaw.snd_snd
  have hf : PolyRaw (fun y : (Inst × (List ℕ × ℕ)) × ℕ =>
      List.replicate (wG (qq y.1.1) y.1.2.1 y.2) ((6, y.1.2.2, y.2) : Lab)) :=
    p_rep ((PolyRaw.pair hy1 (PolyRaw.pair hy2 PolyRaw.snd)).comp p_wG)
      (PolyRaw.pair (PolyRaw.const 6) (PolyRaw.pair hy3 PolyRaw.snd))
      (Polynomial.C 2) (fun y => by
        have := wG_le (qq y.1.1) y.1.2.1 y.2
        simpa using this)
  exact (PolyRaw.listFlatMap hr hf).congr fun x => rfl

private theorem p_labFill : PolyRaw labFill := by
  have hr := PolyRaw.range
    (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 6) p_qq) (PolyRaw.const 2))
    (Polynomial.C 6 * Polynomial.X + Polynomial.C 2) (fun i => by
      have := qq_le_len i
      rw [eval_lin]
      omega)
  exact (PolyRaw.listMap (f := fun i j => ((6, nS i, j) : Lab)) hr
    (PolyRaw.pair (PolyRaw.const 6) (PolyRaw.pair (PolyRaw.fst.comp p_nS) PolyRaw.snd))).congr
    fun i => rfl

private theorem p_labels : PolyRaw labels := by
  have hG : PolyRaw labG :=
    (PolyRaw.cons (PolyRaw.const ((4, 0, 0) : Lab))
      (PolyRaw.append (PolyRaw.append p_labGads p_labFill)
      (PolyRaw.const [((5, 0, 0) : Lab)]))).congr fun i => rfl
  exact (PolyRaw.cons (PolyRaw.const ((0, 0, 0) : Lab)) (PolyRaw.append (PolyRaw.append
    (PolyRaw.append p_labA p_labB) hG) (PolyRaw.const [((1, 0, 0) : Lab)]))).congr fun i => rfl

private theorem p_ord : PolyRaw (fun p : Lab × Lab => ord p.1 p.2) := by
  have a1 : PolyRaw (fun p : Lab × Lab => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have a2 : PolyRaw (fun p : Lab × Lab => p.1.2.1) := PolyRaw.fst.comp PolyRaw.snd_fst
  have a3 : PolyRaw (fun p : Lab × Lab => p.1.2.2) := PolyRaw.fst.comp PolyRaw.snd_snd
  have b1 : PolyRaw (fun p : Lab × Lab => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have b2 : PolyRaw (fun p : Lab × Lab => p.2.2.1) := PolyRaw.snd.comp PolyRaw.snd_fst
  have b3 : PolyRaw (fun p : Lab × Lab => p.2.2.2) := PolyRaw.snd.comp PolyRaw.snd_snd
  have e (k : ℕ) (f : Lab × Lab → ℕ) (hf : PolyRaw f) :
      PolyRaw (fun p : Lab × Lab => decide (f p = k)) := pEq hf (PolyRaw.const k)
  have d1 : PolyRaw (fun p : Lab × Lab => decide (p.1.1 = 0) && !decide (p.2.1 = 0)) :=
    pAnd (e 0 _ a1) (pNot (e 0 _ b1))
  have d2 : PolyRaw (fun p : Lab × Lab => decide (p.2.1 = 1) && !decide (p.1.1 = 1)) :=
    pAnd (e 1 _ b1) (pNot (e 1 _ a1))
  have d3 : PolyRaw (fun p : Lab × Lab => decide (p.1.1 = p.2.1) &&
      (decide (p.1.1 = 2) || decide (p.1.1 = 3)) && decide (p.1.2.2 < p.2.2.2)) :=
    pAnd (pAnd (pEq a1 b1) (pOr (e 2 _ a1) (e 3 _ a1))) (pLt a3 b3)
  have d4 : PolyRaw (fun p : Lab × Lab => decide (p.1.1 = 4) &&
      (decide (p.2.1 = 5) || decide (p.2.1 = 6))) :=
    pAnd (e 4 _ a1) (pOr (e 5 _ b1) (e 6 _ b1))
  have d5 : PolyRaw (fun p : Lab × Lab => decide (p.1.1 = 6) && decide (p.2.1 = 5)) :=
    pAnd (e 6 _ a1) (e 5 _ b1)
  have d6 : PolyRaw (fun p : Lab × Lab => decide (p.1.1 = 6) && decide (p.2.1 = 6) &&
      decide (p.1.2.1 = p.2.2.1) && decide (p.1.2.2 < p.2.2.2)) :=
    pAnd (pAnd (pAnd (e 6 _ a1) (e 6 _ b1)) (pEq a2 b2)) (pLt a3 b3)
  have h := pOr (pOr (pOr (pOr (pOr d1 d2) d3) d4) d5) d6
  refine h.congr fun p => ?_
  obtain ⟨⟨x1, x2, x3⟩, ⟨y1, y2, y3⟩⟩ := p
  simp only [ord]

private theorem p_pairsOf {α : Type} [BitstringEncoding α] {L : α → List Lab} (hL : PolyRaw L) :
    PolyRaw (fun a => pairsOf (L a)) := by
  have hl : PolyRaw (fun y : (α × (Lab × ℕ)) × (Lab × ℕ) => (y.1.2.1, y.2.1)) :=
    PolyRaw.pair (PolyRaw.fst.comp PolyRaw.snd_fst) (PolyRaw.snd.comp PolyRaw.fst)
  have hin : PolyRaw (fun y : (α × (Lab × ℕ)) × (Lab × ℕ) =>
      if ord y.1.2.1 y.2.1 then [(y.1.2.2, y.2.2)] else []) :=
    PolyRaw.ite (hl.comp p_ord)
      (PolyRaw.singleton (PolyRaw.pair (PolyRaw.fst.comp PolyRaw.snd_snd) PolyRaw.snd_snd))
      PolyRaw.nil
  have hmid := PolyRaw.listFlatMapIdx (h := fun x : α × (Lab × ℕ) => L x.1)
    (f := fun x r => if ord x.2.1 r.1 then [(x.2.2, r.2)] else []) (PolyRaw.fst.comp hL) hin
  have h := PolyRaw.listFlatMapIdx (h := L) (f := fun a p => (L a).zipIdx.flatMap fun r =>
    if ord p.1 r.1 then [(p.2, r.2)] else []) hL hmid
  exact h.congr fun a => rfl

private theorem p_pairs : PolyRaw (fun i : Inst => pairsOf (labels i)) := p_pairsOf p_labels

private theorem p_target : PolyRaw target :=
  (PolyRaw.pair (PolyRaw.listMap (f := fun _ _ => (1 : ℕ)) p_labels (PolyRaw.const 1))
    (PolyRaw.pair p_mP (PolyRaw.pair p_pairs (PolyRaw.natAdd p_T (PolyRaw.const 2))))).congr
    fun _ => rfl

private theorem p_dups : PolyRaw (fun s : List ℕ => (dups s).length) := by
  have h : PolyRaw dups := by
    refine PolyRaw.listFlatMapIdx (h := fun s : List ℕ => s) (f := fun s p => s.zipIdx.flatMap
      fun r => if decide (p.2 < r.2) && decide (p.1 = r.1) then [0] else []) PolyRaw.id ?_
    refine PolyRaw.listFlatMapIdx (h := fun x : List ℕ × (ℕ × ℕ) => x.1)
      (f := fun x r => if decide (x.2.2 < r.2) && decide (x.2.1 = r.1) then [0] else [])
      PolyRaw.fst ?_
    exact PolyRaw.ite (pAnd (pLt (PolyRaw.fst.comp PolyRaw.snd_snd) PolyRaw.snd_snd)
      (pEq (PolyRaw.fst.comp PolyRaw.snd_fst) PolyRaw.snd_fst)) (PolyRaw.const [0]) PolyRaw.nil
  exact h.comp PolyRaw.length

private theorem p_okb : PolyRaw okb := by
  have hgood : PolyRaw (fun x : Inst × List ℕ => goodSet x.1.1 x.2) := by
    have h3 := pCount (s := fun x : Inst × List ℕ => x.2) (p := fun x y => decide (3 * x.1.1 ≤ y))
      PolyRaw.snd (pLe (PolyRaw.natMul (PolyRaw.const 3) (PolyRaw.fst.comp (PolyRaw.fst.comp
        PolyRaw.fst))) PolyRaw.snd)
    exact (pAnd (pAnd (pEq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.const 3))
      (pEq h3 (PolyRaw.const 0))) (pEq (PolyRaw.snd.comp p_dups) (PolyRaw.const 0))).congr
      fun x => rfl
  have hbad := pCount (s := fun i : Inst => i.2) (p := fun i s => !goodSet i.1 s) PolyRaw.snd
    (pNot hgood)
  exact (pAnd (pEq hbad (PolyRaw.const 0)) (pLe PolyRaw.fst p_nS)).congr fun i => rfl

private theorem polyReduceInst : PolyRaw reduceInst :=
  (PolyRaw.ite p_okb p_target (PolyRaw.const junk)).congr fun _ => rfl

end Poly

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
  MetaMathlibExt.Complexity.KeyTheorems.PHCollapse in
private theorem x3c_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed ExactCoverBy3Sets.exactCoverBy3SetsDec
      precedenceConstrainedSchedulingHierarchicParallelDec := by
  have hc : PolyCanonical Inst :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  have hd : FrameLoop.PolyDecodable Inst :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat))
  refine ⟨fun x => bitEncode ((bitDecode (α := Inst) x).elim junk reduceInst),
    (PolyRaw.decodeElim hc hd polyReduceInst junk).comp polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none =>
    simp [ExactCoverBy3Sets.exactCoverBy3SetsDec,
      precedenceConstrainedSchedulingHierarchicParallelDec,
      hx, bitDecode_bitEncode, junk_not_wellFormed]
  | some i =>
    simp only [ExactCoverBy3Sets.exactCoverBy3SetsDec,
      precedenceConstrainedSchedulingHierarchicParallelDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact reduceInst_correct i

/-- **SAT reduces to PRECEDENCE CONSTRAINED SCHEDULING for hierarchic parallel graphs.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Mayr (1981), Theorem 1; Johnson (1983), [SS9]. -/
public theorem satDec_polyManyOneRed_precedenceConstrainedSchedulingHierarchicParallel :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec precedenceConstrainedSchedulingHierarchicParallelDec :=
  Cslib.Complexity.PolyManyOneRed.trans ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets
    x3c_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallel

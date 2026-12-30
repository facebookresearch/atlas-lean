/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4FreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# SAT reduces to EDGE PARTITION INTO TRIANGLES for K₄-free graphs

`satDec_polyManyOneRed_edgePartitionIntoTrianglesK4Free` reduces SAT to EDGE PARTITION INTO
TRIANGLES for `K₄`-free graphs in polynomial time, through MONOTONE 3-SAT
(`MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat.monotoneThreeSat_npComplete`). Every graph
that the reduction builds from a well-formed formula is tripartite. The construction of these
graphs is derived here.

Source:
D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 3 (1982),
182-195, doi:10.1016/0196-6774(82)90018-9 (problem [1] EDGE-PARTITION INTO TRIANGLES and its
comment);
I. Holyer, "The NP-completeness of some edge-partition problems", SIAM Journal on Computing 10
(1981), 713-717, doi:10.1137/0210054;
C. J. Colbourn, "The complexity of completing partial Latin squares", Discrete Applied
Mathematics 8 (1984), 25-30, doi:10.1016/0166-218X(84)90075-1.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4Free

open EdgePartitionIntoTriangles (EdgePartitionIntoTrianglesInstance Graph
  EdgePartitionIntoTrianglesFeasible)

/-! ### Graphs with three independent parts -/

section Tripartite

variable {V : Type} {part : V → ℕ} {S : List (V × V)} {num : V → ℕ} {n : ℕ}

-- A set `T` of triangles `(a, b, c)`, one vertex in each of the parts `0, 1, 2`, that covers every
-- edge exactly once.
private structure Splits (part : V → ℕ) (E : V → V → Prop) (T : V → V → V → Prop) : Prop where
  edges : ∀ {a b c}, T a b c → E a b ∧ E a c ∧ E b c
  third : ∀ {a b}, E a b → part a = 0 → part b = 1 → ∃! c, T a b c
  second : ∀ {a c}, E a c → part a = 0 → part c = 2 → ∃! b, T a b c
  first : ∀ {b c}, E b c → part b = 1 → part c = 2 → ∃! a, T a b c

-- The instance on `n` vertices with the edges `S`, where `num` numbers the vertices.
private abbrev numbered (num : V → ℕ) (n : ℕ) (S : List (V × V)) :
    EdgePartitionIntoTrianglesInstance :=
  (n, S.map fun e => (num e.1, num e.2))

variable (hnum : Function.Injective num) (hn : ∀ e ∈ S, num e.1 < n ∧ num e.2 < n)
  (hpart : ∀ e ∈ S, part e.1 < part e.2 ∧ part e.2 < 3)

include hnum hn hpart in
private theorem numbered_wellFormed (hS : S.Nodup) :
    EdgePartitionIntoTriangles.WellFormed (numbered num n S) := by
  have hinj : Function.Injective fun e : V × V => (num e.1, num e.2) := fun e f h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hnum h.1) (hnum h.2)
  refine ⟨hS.map hinj, ?_⟩
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, not_exists,
    not_and, Prod.mk.injEq]
  refine fun e he => ⟨(hn e he).1, (hn e he).2, fun h => ?_, fun f hf h₁ h₂ => ?_⟩
  · have := (hpart e he).1
    rw [hnum h] at this
    omega
  · have h₃ := (hpart e he).1
    have h₄ := (hpart f hf).1
    rw [hnum h₁, hnum h₂] at h₄
    omega

include hnum hpart in
private theorem numbered_adj {u v : Fin n} : (Graph (numbered num n S)).Adj u v ↔
    ∃ a b, ((a, b) ∈ S ∨ (b, a) ∈ S) ∧ num a = u ∧ num b = v := by
  rw [show (Graph (numbered num n S)).Adj u v ↔ _ from SimpleGraph.fromRel_adj _ _ _]
  simp only [numbered, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨-, ⟨a, b, h, h₁, h₂⟩ | ⟨a, b, h, h₁, h₂⟩⟩
    · exact ⟨a, b, .inl h, h₁, h₂⟩
    · exact ⟨b, a, .inr h, h₂, h₁⟩
  · rintro ⟨a, b, h, ha, hb⟩
    refine ⟨fun huv => ?_, h.imp (fun h => ⟨a, b, h, ha, hb⟩) fun h => ⟨b, a, h, hb, ha⟩⟩
    have hab : a = b := hnum (by rw [ha, hb, huv])
    subst hab
    exact lt_irrefl _ (hpart (a, a) (by tauto)).1

include hnum hpart in
private theorem numbered_cliqueFree : (Graph (numbered num n S)).CliqueFree 4 := by
  let col : V → Fin 3 := fun v => Fin.ofNat 3 (part v)
  have hcol : ∀ a b, (a, b) ∈ S → col a ≠ col b := fun a b h he => by
    have h₁ : part a < part b ∧ part b < 3 := hpart (a, b) h
    simp only [col, Fin.ofNat, Fin.mk.injEq] at he
    omega
  refine SimpleGraph.Colorable.cliqueFree (n := 3) ⟨SimpleGraph.Coloring.mk
    (fun u => Function.extend num col 0 u) fun {u v} huv => ?_⟩ (by omega)
  obtain ⟨a, b, h, ha, hb⟩ := (numbered_adj hnum hpart).mp huv
  rw [← ha, ← hb, hnum.extend_apply, hnum.extend_apply]
  exact h.elim (hcol a b) fun h => (hcol b a h).symm

include hnum hn hpart in
private theorem numbered_feasible : EdgePartitionIntoTrianglesFeasible (numbered num n S) ↔
    ∃ T, Splits part (fun a b => (a, b) ∈ S) T := by
  classical
  have hlt {a b : V} (h : (a, b) ∈ S ∨ (b, a) ∈ S) : num a < n ∧ num b < n :=
    h.elim (fun h => hn _ h) fun h => (hn _ h).symm
  have hne {a b : V} (h : (a, b) ∈ S ∨ (b, a) ∈ S) :
      part a ≠ part b ∧ part a < 3 ∧ part b < 3 := by
    rcases h with h | h <;> have := hpart _ h <;> dsimp only at this <;> omega
  have hor {a b : V} (h : (a, b) ∈ S ∨ (b, a) ∈ S) (hab : part a < part b) : (a, b) ∈ S :=
    h.resolve_right fun h => lt_asymm hab (hpart _ h).1
  constructor
  · rintro ⟨C, hcl, hcov⟩
    let on (a : V) (t : Finset (Fin n)) : Prop := ∃ u ∈ t, (u : ℕ) = num a
    -- An edge has exactly one third vertex in the triangle that covers it.
    have key : ∀ a b, ((a, b) ∈ S ∨ (b, a) ∈ S) → ∃! c, ((a, c) ∈ S ∨ (c, a) ∈ S) ∧
        ((b, c) ∈ S ∨ (c, b) ∈ S) ∧ ∃ t ∈ C, on a t ∧ on b t ∧ on c t := by
      intro a b hab
      obtain ⟨ha, hb⟩ := hlt hab
      obtain ⟨t, ⟨ht, hat, hbt⟩, huniq⟩ := hcov ⟨num a, ha⟩ ⟨num b, hb⟩
        ((numbered_adj hnum hpart).mpr ⟨a, b, hab, rfl, rfl⟩)
      have hne' : (⟨num a, ha⟩ : Fin n) ≠ ⟨num b, hb⟩ := fun h =>
        (hne hab).1 (congrArg part (hnum (congrArg Fin.val h)))
      obtain ⟨w, hwt, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {⟨num a, ha⟩, ⟨num b, hb⟩}) (t := t)
        (by rw [(hcl t ht).card_eq]; exact Nat.lt_succ_of_le Finset.card_le_two)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      have htw : t = {⟨num a, ha⟩, ⟨num b, hb⟩, w} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · simp [Finset.insert_subset_iff, hat, hbt, hwt]
        · rw [(hcl t ht).card_eq, Finset.card_eq_three.mpr
            ⟨_, _, _, hne', Ne.symm hw.1, Ne.symm hw.2, rfl⟩]
      obtain ⟨a', c, h₁, ha', hc⟩ := (numbered_adj hnum hpart).mp
        ((hcl t ht).isClique hat hwt (Ne.symm hw.1))
      obtain ⟨b', c', h₂, hb', hc'⟩ := (numbered_adj hnum hpart).mp
        ((hcl t ht).isClique hbt hwt (Ne.symm hw.2))
      obtain rfl := hnum ha'
      obtain rfl := hnum hb'
      obtain rfl := hnum (hc.trans hc'.symm)
      refine ⟨c, ⟨h₁, h₂, t, ht, ⟨_, hat, rfl⟩, ⟨_, hbt, rfl⟩, ⟨_, hwt, hc.symm⟩⟩, ?_⟩
      rintro d ⟨h₃, h₄, t', ht', ⟨u, hu, hua⟩, ⟨v, hv, hvb⟩, ⟨x, hx, hxd⟩⟩
      obtain rfl : u = ⟨num a', ha⟩ := Fin.ext hua
      obtain rfl : v = ⟨num b', hb⟩ := Fin.ext hvb
      rw [huniq t' ⟨ht', hu, hv⟩, htw] at hx
      rcases (by simpa using hx : x = _ ∨ x = _ ∨ x = _) with rfl | rfl | rfl
      · exact absurd (congrArg part (hnum hxd)) (hne h₃).1
      · exact absurd (congrArg part (hnum hxd)) (hne h₄).1
      · exact hnum (hxd.symm.trans hc.symm)
    refine ⟨fun a b c => (a, b) ∈ S ∧ (a, c) ∈ S ∧ (b, c) ∈ S ∧ ∃ t ∈ C, on a t ∧ on b t ∧ on c t,
      fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun {a b} h ha hb => ?_, fun {a c} h ha hc => ?_,
      fun {b c} h hb hc => ?_⟩
    · obtain ⟨c, ⟨h₁, h₂, t, ht, h₃, h₄, h₅⟩, huniq⟩ := key a b (.inl h)
      have := hne h₁
      have := hne h₂
      refine ⟨c, ⟨h, hor h₁ (by omega), hor h₂ (by omega), t, ht, h₃, h₄, h₅⟩, ?_⟩
      exact fun d hd => huniq d ⟨.inl hd.2.1, .inl hd.2.2.1, hd.2.2.2⟩
    · obtain ⟨b, ⟨h₁, h₂, t, ht, h₃, h₄, h₅⟩, huniq⟩ := key a c (.inl h)
      have := hne h₁
      have := hne h₂
      refine ⟨b, ⟨hor h₁ (by omega), h, hor h₂.symm (by omega), t, ht, h₃, h₅, h₄⟩, ?_⟩
      rintro d ⟨h₆, -, h₇, t', ht', h₈, h₉, h₁₀⟩
      exact huniq d ⟨.inl h₆, .inr h₇, t', ht', h₈, h₁₀, h₉⟩
    · obtain ⟨a, ⟨h₁, h₂, t, ht, h₃, h₄, h₅⟩, huniq⟩ := key b c (.inl h)
      have := hne h₁
      have := hne h₂
      refine ⟨a, ⟨hor h₁.symm (by omega), hor h₂.symm (by omega), h, t, ht, h₅, h₃, h₄⟩, ?_⟩
      rintro d ⟨h₆, h₇, -, t', ht', h₈, h₉, h₁₀⟩
      exact huniq d ⟨.inr h₆, .inr h₇, t', ht', h₉, h₁₀, h₈⟩
  · rintro ⟨T, hT⟩
    have hparts {a b c : V} (h : T a b c) : part a = 0 ∧ part b = 1 ∧ part c = 2 := by
      have h₁ := hpart _ (hT.edges h).1
      have h₂ := hpart _ (hT.edges h).2.2
      dsimp only at h₁ h₂
      omega
    -- The vertex numbers of a triangle.
    let tri (a b c : V) : Finset (Fin n) :=
      Finset.univ.filter fun u => (u : ℕ) = num a ∨ (u : ℕ) = num b ∨ (u : ℕ) = num c
    have htri {a b c v : V} {u : Fin n} (hu : num v = u) :
        u ∈ tri a b c ↔ v = a ∨ v = b ∨ v = c := by
      simp [tri, ← hu, hnum.eq_iff]
    -- Exactly one triangle contains both ends of an edge.
    have main (a b : V) (hab : (a, b) ∈ S) : ∃ x y z, T x y z ∧ (a = x ∨ a = y ∨ a = z) ∧
        (b = x ∨ b = y ∨ b = z) ∧ ∀ x' y' z', T x' y' z' → (a = x' ∨ a = y' ∨ a = z') →
          (b = x' ∨ b = y' ∨ b = z') → x' = x ∧ y' = y ∧ z' = z := by
      have pick {x y z d : V} (h : T x y z) (hd : d = x ∨ d = y ∨ d = z) :
          (part d = 0 → x = d) ∧ (part d = 1 → y = d) ∧ (part d = 2 → z = d) := by
        have := hparts h
        rcases hd with rfl | rfl | rfl <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
          first | rfl | omega
      have hp := hpart _ hab
      dsimp only at hp
      rcases (by omega : part a = 0 ∧ part b = 1 ∨ part a = 0 ∧ part b = 2 ∨
        part a = 1 ∧ part b = 2) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · obtain ⟨c, hc, huniq⟩ := hT.third hab h₁ h₂
        refine ⟨a, b, c, hc, by simp, by simp, fun x y z h ha hb => ?_⟩
        obtain rfl := (pick h ha).1 h₁
        obtain rfl := (pick h hb).2.1 h₂
        exact ⟨rfl, rfl, huniq _ h⟩
      · obtain ⟨c, hc, huniq⟩ := hT.second hab h₁ h₂
        refine ⟨a, c, b, hc, by simp, by simp, fun x y z h ha hb => ?_⟩
        obtain rfl := (pick h ha).1 h₁
        obtain rfl := (pick h hb).2.2 h₂
        exact ⟨rfl, huniq _ h, rfl⟩
      · obtain ⟨c, hc, huniq⟩ := hT.first hab h₁ h₂
        refine ⟨c, a, b, hc, by simp, by simp, fun x y z h ha hb => ?_⟩
        obtain rfl := (pick h ha).2.1 h₁
        obtain rfl := (pick h hb).2.2 h₂
        exact ⟨huniq _ h, rfl, rfl⟩
    refine ⟨Finset.univ.filter fun t => ∃ a b c, T a b c ∧ t = tri a b c, fun t ht => ?_,
      fun u v huv => ?_⟩
    · obtain ⟨a, b, c, h, rfl⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨hab, hac, hbc⟩ := hT.edges h
      have h₁ := hn _ hab
      have h₂ := hn _ hbc
      have e : tri a b c = {⟨num a, h₁.1⟩, ⟨num b, h₁.2⟩, ⟨num c, h₂.2⟩} := by
        ext u
        simp [tri, Fin.ext_iff]
      rw [e, SimpleGraph.is3Clique_triple_iff, numbered_adj hnum hpart, numbered_adj hnum hpart,
        numbered_adj hnum hpart]
      exact ⟨⟨a, b, .inl hab, rfl, rfl⟩, ⟨a, c, .inl hac, rfl, rfl⟩, ⟨b, c, .inl hbc, rfl, rfl⟩⟩
    · obtain ⟨a, b, h, ha, hb⟩ := (numbered_adj hnum hpart).mp huv
      obtain ⟨x, y, z, hxyz, hax, hbx, huniq⟩ : ∃ x y z, T x y z ∧ (a = x ∨ a = y ∨ a = z) ∧
          (b = x ∨ b = y ∨ b = z) ∧ ∀ x' y' z', T x' y' z' → (a = x' ∨ a = y' ∨ a = z') →
            (b = x' ∨ b = y' ∨ b = z') → x' = x ∧ y' = y ∧ z' = z := by
        rcases h with h | h
        · exact main a b h
        · obtain ⟨x, y, z, h₁, h₂, h₃, h₄⟩ := main b a h
          exact ⟨x, y, z, h₁, h₃, h₂, fun x' y' z' h ha hb => h₄ x' y' z' h hb ha⟩
      refine ⟨tri x y z, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, z, hxyz, rfl⟩,
        (htri ha).mpr hax, (htri hb).mpr hbx⟩, ?_⟩
      rintro t ⟨ht, hut, hvt⟩
      obtain ⟨x', y', z', h', rfl⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨rfl, rfl, rfl⟩ := huniq x' y' z' h' ((htri ha).mp hut) ((htri hb).mp hvt)
      rfl

end Tripartite

/-! ### The graph of a choice problem

The positions `i < N`, where `3 ∣ N`, are grouped in threes `3 g, 3 g + 1, 3 g + 2`, and a
symmetric relation `K` says which positions conflict. The graph below has an edge partition into
triangles exactly when one can choose a position in each group so that no two chosen positions
conflict (`choice_of_splits`, `splits_of_choice`).
-/

-- A vertex is a triple whose first entry is its kind. There are three independent parts.
--
-- * Part `0`, the hubs: `(0, h, 0)` for `h < 3`, and one private hub `(1, i, 0)` for each
--   position `i`.
-- * Part `1`: `(2, i, j)` and `(3, i, j)` for `i, j < N`, and one vertex `(4, g, 0)` for each
--   group `g`.
-- * Part `2`: `(5, i, j)` and `(6, i, j)` for `i, j < N`, and one vertex `(7, g, 0)` for each
--   group `g`.
--
-- The position `i` has a cycle that visits, for `j = 0, …, N - 1`, the vertices `(6, i, j)`,
-- `(2, i, j)`, `(5, i, j)`, `(3, i, j)`; all of them are joined to the hubs `(0, 0, 0)` and
-- `(1, i, 0)`. If `i` and `j` conflict, the cycles of `i` and `j` share their vertices of the kinds
-- `2` and `5` at the places `(i, j)` and `(j, i)`: those vertices are `(2, slot K i j)` and
-- `(5, slot K i j)`. In the group `g`, the three edges from `(3, i, i)` to `(5, i, i)` belong to a
-- cube, whose other edges join `(3, i, i)` to `(5, rot i, rot i)` and to `(7, g, 0)`, and
-- `(4, g, 0)` to `(5, i, i)`; its eight vertices are joined to the hubs `(0, h, 0)`.
private abbrev Vtx := ℕ × ℕ × ℕ

private def part (v : Vtx) : ℕ := if v.1 < 2 then 0 else if v.1 < 5 then 1 else 2

private def same (p q : ℕ × ℕ) : Bool := decide (p.1 = q.1) && decide (p.2 = q.2)

-- The place after `j` on a cycle.
private def next (N j : ℕ) : ℕ := if j + 1 = N then 0 else j + 1

-- The position after `i` in its group, in cyclic order.
private def rot (i : ℕ) : ℕ := if 3 * (i / 3) + 2 = i then i - 2 else i + 1

-- The common name of the places `(i, j)` and `(j, i)` if `i` and `j` conflict, else `(i, j)`.
private def slot (K : ℕ → ℕ → Bool) (i j : ℕ) : ℕ × ℕ :=
  if K i j && decide (j < i) then (j, i) else (i, j)

-- The vertices in the parts `1` and `2`.
private def valid (K : ℕ → ℕ → Bool) (N : ℕ) (v : Vtx) : Bool :=
  if decide (v.1 = 4) || decide (v.1 = 7) then decide (3 * v.2.1 < N) && decide (v.2.2 = 0)
  else decide (v.2.1 < N) && decide (v.2.2 < N) &&
    (decide (v.1 = 3) || decide (v.1 = 6) ||
      (decide (v.1 = 2) || decide (v.1 = 5)) && same (slot K v.2.1 v.2.2) v.2)

-- The edges from a hub `a` to a vertex `v` in the part `1` or `2`.
private def hubs (K : ℕ → ℕ → Bool) (a v : Vtx) : Bool :=
  decide (a.2.2 = 0) &&
    if decide (a.1 = 0) then
      decide (a.2.1 = 0) || (decide (a.2.1 = 1) || decide (a.2.1 = 2)) &&
        (decide (v.1 = 4) || decide (v.1 = 7) ||
          (decide (v.1 = 3) || decide (v.1 = 5)) && decide (v.2.1 = v.2.2))
    else !(decide (v.1 = 4) || decide (v.1 = 7)) && (decide (a.2.1 = v.2.1) ||
      (decide (v.1 = 2) || decide (v.1 = 5)) && K v.2.1 v.2.2 && decide (a.2.1 = v.2.2))

-- The edges from a vertex `b` in the part `1` to a vertex `c` in the part `2`.
private def rims (K : ℕ → ℕ → Bool) (N : ℕ) (b c : Vtx) : Bool :=
  decide (b.1 = 2) && (decide (c.1 = 5) && same c.2 b.2 ||
      decide (c.1 = 6) && same b.2 (slot K c.2.1 c.2.2)) ||
    decide (b.1 = 3) && (decide (c.1 = 5) && (same c.2 (slot K b.2.1 b.2.2) ||
        decide (b.2.1 = b.2.2) && same c.2 (rot b.2.1, rot b.2.1)) ||
      decide (c.1 = 6) && same c.2 (b.2.1, next N b.2.2) ||
      decide (c.1 = 7) && decide (b.2.1 = b.2.2) && decide (c.2.1 = b.2.1 / 3)) ||
    decide (b.1 = 4) && decide (c.1 = 5) && decide (c.2.1 = c.2.2) && decide (b.2.1 = c.2.1 / 3)

-- The edges, each directed from its lower to its higher part.
private def edge (K : ℕ → ℕ → Bool) (N : ℕ) (a b : Vtx) : Bool :=
  valid K N b && if decide (a.1 < 2) then hubs K a b else valid K N a && rims K N a b

private theorem same_iff {p q : ℕ × ℕ} : same p q = true ↔ p = q := by
  simp [same, Prod.ext_iff]

private theorem part_eq_zero {v : Vtx} : part v = 0 ↔ v.1 < 2 := by
  unfold part
  split_ifs <;> simp <;> omega

private theorem rot_spec (i : ℕ) : rot i / 3 = i / 3 ∧ rot i ≠ i ∧ rot (rot i) ≠ i ∧
    rot (rot i) / 3 = i / 3 ∧ rot (rot i) ≠ rot i ∧ rot (rot (rot i)) = i := by
  simp only [rot]
  split_ifs <;> omega

private theorem eq_of_div {i j : ℕ} (h : i / 3 = j / 3) : i = j ∨ i = rot j ∨ i = rot (rot j) := by
  simp only [rot]
  split_ifs <;> omega

section Neighbours

variable {K : ℕ → ℕ → Bool} {N : ℕ} (hN : 3 ∣ N) (hK : ∀ i j, K i j = K j i)

include hN in
private theorem rot_lt {i : ℕ} (hi : i < N) : rot i < N := by
  simp only [rot]
  split_ifs <;> omega

private theorem next_lt {j : ℕ} (hj : j < N) : next N j < N := by
  simp only [next]
  split_ifs <;> omega

private theorem next_inj {j j' : ℕ} (h : next N j = next N j') : j = j' := by
  simp only [next] at h
  split_ifs at h <;> omega

private theorem next_surj {j : ℕ} (hj : j < N) : ∃ j' < N, next N j' = j := by
  by_cases h : j = 0
  · exact ⟨N - 1, by omega, by simp only [next]; split_ifs <;> omega⟩
  · exact ⟨j - 1, by omega, by simp only [next]; split_ifs <;> omega⟩

private theorem slot_self (i : ℕ) : slot K i i = (i, i) := by simp [slot]

private theorem slot_or (i j : ℕ) :
    slot K i j = (i, j) ∨ K i j = true ∧ slot K i j = (j, i) ∧ j < i := by
  by_cases h : K i j = true <;> by_cases h' : j < i <;> simp [slot, h, h']

include hK in
private theorem slot_comm {i j : ℕ} (h : K i j = true) : slot K j i = slot K i j := by
  have h' := (hK j i).trans h
  simp only [slot, h, h', Bool.true_and, decide_eq_true_eq]
  split_ifs <;> first | rfl | (simp only [Prod.mk.injEq]; omega)

include hK in
private theorem slot_slot (i j : ℕ) : slot K (slot K i j).1 (slot K i j).2 = slot K i j := by
  rcases slot_or (K := K) i j with h | ⟨h, h', -⟩
  · rw [h, h]
  · rw [h', slot_comm hK h, h']

private theorem slot_lt {i j : ℕ} (hi : i < N) (hj : j < N) :
    (slot K i j).1 < N ∧ (slot K i j).2 < N := by
  rcases slot_or (K := K) i j with h | ⟨-, h, -⟩ <;> rw [h] <;> exact ⟨by assumption, by assumption⟩

include hK in
private theorem slot_eq {i j i' j' : ℕ} : slot K i j = slot K i' j' ↔
    i' = i ∧ j' = j ∨ K i j = true ∧ i' = j ∧ j' = i := by
  constructor
  · intro h
    simp only [slot, Bool.and_eq_true, decide_eq_true_eq] at h
    split_ifs at h with h₁ h₂ h₂ <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨h₁.1, rfl, rfl⟩
    · exact .inr ⟨(hK _ _).trans h₂.1, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨h, rfl, rfl⟩)
    · rfl
    · exact (slot_comm hK h).symm

private theorem edge_part {a b : Vtx} (h : edge K N a b = true) : part a < part b ∧ part b < 3 := by
  obtain ⟨k, i, j⟩ := a
  obtain ⟨l, i', j'⟩ := b
  simp only [edge, valid, rims, part] at h ⊢
  split_ifs at h ⊢ <;> simp_all <;> omega

private theorem edge_iff {a b : Vtx} (h : 2 ≤ a.1) :
    edge K N a b = true ↔ valid K N a = true ∧ valid K N b = true ∧ rims K N a b = true := by
  simp only [edge, Nat.not_lt.mpr h, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true]
  tauto

private theorem edge_hub {a b : Vtx} (h : a.1 < 2) :
    edge K N a b = true ↔ valid K N b = true ∧ hubs K a b = true := by
  simp only [edge, h, decide_true, ite_true, Bool.and_eq_true]

include hK in
private theorem valid_slot {k i j : ℕ} (hk : k = 2 ∨ k = 5) (hi : i < N) (hj : j < N) :
    valid K N (k, slot K i j) = true := by
  have h := slot_lt (K := K) hi hj
  rcases hk with rfl | rfl <;> simp [valid, same_iff, slot_slot hK, h]

include hK in
private theorem valid_diag {k i : ℕ} (hk : k = 2 ∨ k = 5) (hi : i < N) :
    valid K N (k, i, i) = true := by
  simpa only [slot_self] using valid_slot hK hk hi hi

private theorem valid_cell {k i j : ℕ} (hk : k = 3 ∨ k = 6) :
    valid K N (k, i, j) = true ↔ i < N ∧ j < N := by
  rcases hk with rfl | rfl <;> simp [valid]

private theorem valid_group {k g j : ℕ} (hk : k = 4 ∨ k = 7) :
    valid K N (k, g, j) = true ↔ 3 * g < N ∧ j = 0 := by
  rcases hk with rfl | rfl <;> simp [valid]

-- The neighbours of the vertices in the part `1`, apart from the hubs.

include hK in
private theorem edge_two {i j : ℕ} (hi : i < N) (hj : j < N) {c : Vtx} :
    edge K N (2, slot K i j) c = true ↔
      c = (5, slot K i j) ∨ c = (6, i, j) ∨ K i j = true ∧ c = (6, j, i) := by
  obtain ⟨k, p, q⟩ := c
  rw [edge_iff (by simp)]
  constructor
  · rintro ⟨-, -, h⟩
    have h : k = 5 ∧ (p, q) = slot K i j ∨
        k = 6 ∧ (p = i ∧ q = j ∨ K i j = true ∧ p = j ∧ q = i) := by
      simpa [rims, same_iff, slot_eq hK] using h
    simp only [Prod.mk.injEq]
    tauto
  · rintro (h | h | ⟨h', h⟩) <;> rw [h] <;> refine ⟨valid_slot hK (by simp) hi hj, ?_⟩
    · exact ⟨valid_slot hK (by simp) hi hj, by simp [rims, same_iff]⟩
    · exact ⟨(valid_cell (by simp)).mpr ⟨hi, hj⟩, by simp [rims, same_iff]⟩
    · exact ⟨(valid_cell (by simp)).mpr ⟨hj, hi⟩, by simp [rims, same_iff, slot_comm hK h']⟩

include hK in
private theorem edge_three {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) {c : Vtx} :
    edge K N (3, i, j) c = true ↔ c = (5, slot K i j) ∨ c = (6, i, next N j) := by
  obtain ⟨k, p, q⟩ := c
  rw [edge_iff (by simp)]
  constructor
  · rintro ⟨-, -, h⟩
    simpa [rims, same_iff, hij] using h
  · rintro (h | h) <;> rw [h] <;> refine ⟨(valid_cell (by simp)).mpr ⟨hi, hj⟩, ?_⟩
    · exact ⟨valid_slot hK (by simp) hi hj, by simp [rims, same_iff]⟩
    · exact ⟨(valid_cell (by simp)).mpr ⟨hi, next_lt hj⟩, by simp [rims, same_iff]⟩

include hN hK in
private theorem edge_three_self {i : ℕ} (hi : i < N) {c : Vtx} :
    edge K N (3, i, i) c = true ↔ c = (5, i, i) ∨ c = (6, i, next N i) ∨
      c = (5, rot i, rot i) ∨ c = (7, i / 3, 0) := by
  obtain ⟨k, p, q⟩ := c
  rw [edge_iff (by simp)]
  constructor
  · rintro ⟨-, hv, h⟩
    have h : (k = 5 ∧ (p = i ∧ q = i ∨ p = rot i ∧ q = rot i) ∨ k = 6 ∧ p = i ∧ q = next N i) ∨
        k = 7 ∧ p = i / 3 := by
      simpa [rims, same_iff, slot_self] using h
    have h' : k = 7 → q = 0 := fun hk => ((valid_group (by simp [hk])).mp hv).2
    simp only [Prod.mk.injEq]
    tauto
  · rintro (h | h | h | h) <;> rw [h] <;> refine ⟨(valid_cell (by simp)).mpr ⟨hi, hi⟩, ?_⟩
    · exact ⟨valid_diag hK (by simp) hi, by simp [rims, same_iff, slot_self]⟩
    · exact ⟨(valid_cell (by simp)).mpr ⟨hi, next_lt hi⟩, by simp [rims, same_iff]⟩
    · exact ⟨valid_diag hK (by simp) (rot_lt hN hi), by simp [rims, same_iff]⟩
    · exact ⟨(valid_group (by simp)).mpr ⟨by omega, rfl⟩, by simp [rims]⟩

include hN hK in
private theorem edge_four {i : ℕ} (hi : i < N) {c : Vtx} :
    edge K N (4, i / 3, 0) c = true ↔ c = (5, i, i) ∨ c = (5, rot i, rot i) ∨
      c = (5, rot (rot i), rot (rot i)) := by
  obtain ⟨k, p, q⟩ := c
  have hr := rot_spec i
  rw [edge_iff (by simp)]
  constructor
  · rintro ⟨-, -, h⟩
    obtain ⟨⟨rfl, rfl⟩, hp⟩ : (k = 5 ∧ p = q) ∧ i / 3 = p / 3 := by simpa [rims] using h
    simpa using eq_of_div hp.symm
  · rintro (h | h | h) <;> rw [h] <;> refine ⟨(valid_group (by simp)).mpr ⟨by omega, rfl⟩, ?_⟩
    · exact ⟨valid_diag hK (by simp) hi, by simp [rims]⟩
    · exact ⟨valid_diag hK (by simp) (rot_lt hN hi), by simp [rims, hr]⟩
    · exact ⟨valid_diag hK (by simp) (rot_lt hN (rot_lt hN hi)), by simp [rims, hr]⟩

-- The neighbours of the vertices in the part `2`, apart from the hubs.

include hK in
private theorem edge_five {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) {b : Vtx} :
    2 ≤ b.1 ∧ edge K N b (5, slot K i j) = true ↔
      b = (2, slot K i j) ∨ b = (3, i, j) ∨ K i j = true ∧ b = (3, j, i) := by
  obtain ⟨k, p, q⟩ := b
  constructor
  · rintro ⟨hy, h⟩
    have hne : (slot K i j).1 ≠ (slot K i j).2 := by
      rcases slot_or (K := K) i j with hs | ⟨-, hs, -⟩ <;> rw [hs] <;> simp [hij, hij.symm]
    have h : k = 2 ∧ slot K i j = (p, q) ∨ k = 3 ∧
        ((p = i ∧ q = j ∨ K i j = true ∧ p = j ∧ q = i) ∨
          p = q ∧ slot K i j = (rot p, rot p)) := by
      simpa [rims, same_iff, slot_eq hK, hne] using ((edge_iff hy).mp h).2.2
    have h' : slot K i j ≠ (rot p, rot p) := fun h => hne (by rw [h])
    simp only [Prod.mk.injEq, eq_comm (a := (p, q))]
    tauto
  · rintro (h | h | ⟨h', h⟩) <;> rw [h] <;> refine ⟨by simp, (edge_iff (by simp)).mpr ?_⟩
    · exact ⟨valid_slot hK (by simp) hi hj, valid_slot hK (by simp) hi hj,
        by simp [rims, same_iff]⟩
    · exact ⟨(valid_cell (by simp)).mpr ⟨hi, hj⟩, valid_slot hK (by simp) hi hj,
        by simp [rims, same_iff]⟩
    · exact ⟨(valid_cell (by simp)).mpr ⟨hj, hi⟩, valid_slot hK (by simp) hi hj,
        by simp [rims, same_iff, slot_comm hK h']⟩

include hN hK in
private theorem edge_five_self {i : ℕ} (hi : i < N) {b : Vtx} :
    2 ≤ b.1 ∧ edge K N b (5, i, i) = true ↔ b = (2, i, i) ∨ b = (3, i, i) ∨
      b = (3, rot (rot i), rot (rot i)) ∨ b = (4, i / 3, 0) := by
  obtain ⟨k, p, q⟩ := b
  have hr := rot_spec i
  constructor
  · rintro ⟨hy, h⟩
    obtain ⟨hv, -, h'⟩ := (edge_iff hy).mp h
    have hs : (k = 2 ∧ i = p ∧ i = q ∨ k = 3 ∧ (slot K i i = slot K p q ∨ p = q ∧ i = rot p)) ∨
        k = 4 ∧ p = i / 3 := by
      simpa [rims, same_iff, slot_self] using h'
    rw [slot_eq hK] at hs
    have h₃ : i = rot p → p = rot (rot i) := fun h => by rw [h, (rot_spec p).2.2.2.2.2]
    have h₄ : k = 4 → q = 0 := fun hk => ((valid_group (by simp [hk])).mp hv).2
    simp only [Prod.mk.injEq]
    rcases hs with (⟨rfl, rfl, rfl⟩ | ⟨rfl, (⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩) | ⟨rfl, hp⟩⟩) | ⟨rfl, hp⟩
    · simp
    · simp
    · simp
    · exact .inr (.inr (.inl ⟨rfl, h₃ hp, h₃ hp⟩))
    · exact .inr (.inr (.inr ⟨rfl, hp, h₄ rfl⟩))
  · have hB := valid_diag hK (k := 5) (by simp) hi
    have hi' := rot_lt hN (rot_lt hN hi)
    rintro (h | h | h | h) <;> rw [h] <;> refine ⟨by simp, (edge_iff (by simp)).mpr ⟨?_, hB, ?_⟩⟩
    · exact valid_diag hK (by simp) hi
    · simp [rims, same_iff]
    · exact (valid_cell (by simp)).mpr ⟨hi, hi⟩
    · simp [rims, same_iff, slot_self]
    · exact (valid_cell (by simp)).mpr ⟨hi', hi'⟩
    · simp [rims, same_iff, hr]
    · exact (valid_group (by simp)).mpr ⟨by omega, rfl⟩
    · simp [rims]

include hK in
private theorem edge_six {i j : ℕ} (hi : i < N) (hj : j < N) {b : Vtx} :
    2 ≤ b.1 ∧ edge K N b (6, i, next N j) = true ↔
      b = (2, slot K i (next N j)) ∨ b = (3, i, j) := by
  obtain ⟨k, p, q⟩ := b
  constructor
  · rintro ⟨hy, h⟩
    have h : k = 2 ∧ (p, q) = slot K i (next N j) ∨ k = 3 ∧ i = p ∧ next N j = next N q := by
      simpa [rims, same_iff] using ((edge_iff hy).mp h).2.2
    exact h.imp (fun h => Prod.ext h.1 h.2) fun h => by rw [h.1, h.2.1, next_inj h.2.2]
  · have hQ : valid K N (6, i, next N j) = true := (valid_cell (by simp)).mpr ⟨hi, next_lt hj⟩
    rintro (h | h) <;> rw [h] <;> refine ⟨by simp, (edge_iff (by simp)).mpr ⟨?_, hQ, ?_⟩⟩
    · exact valid_slot hK (by simp) hi (next_lt hj)
    · simp [rims, same_iff]
    · exact (valid_cell (by simp)).mpr ⟨hi, hj⟩
    · simp [rims, same_iff]

include hN in
private theorem edge_seven {i : ℕ} (hi : i < N) {b : Vtx} :
    2 ≤ b.1 ∧ edge K N b (7, i / 3, 0) = true ↔ b = (3, i, i) ∨ b = (3, rot i, rot i) ∨
      b = (3, rot (rot i), rot (rot i)) := by
  obtain ⟨k, p, q⟩ := b
  have hr := rot_spec i
  constructor
  · rintro ⟨hy, h⟩
    obtain ⟨rfl, rfl, hp⟩ : k = 3 ∧ p = q ∧ i / 3 = p / 3 := by
      simpa [rims] using ((edge_iff hy).mp h).2.2
    simpa using eq_of_div hp.symm
  · have hg : valid K N (7, i / 3, 0) = true := (valid_group (by simp)).mpr ⟨by omega, rfl⟩
    have cell {i : ℕ} (hi : i < N) : valid K N (3, i, i) = true :=
      (valid_cell (by simp)).mpr ⟨hi, hi⟩
    rintro (h | h | h) <;> rw [h] <;>
      refine ⟨by simp, (edge_iff (by simp)).mpr ⟨cell ?_, hg, by simp [rims, hr]⟩⟩
    exacts [hi, rot_lt hN hi, rot_lt hN (rot_lt hN hi)]

-- The hubs of the vertices in the parts `1` and `2`.

include hK in
private theorem hub_slot {k i j : ℕ} (hk : k = 2 ∨ k = 5 ∧ i ≠ j) (hi : i < N) (hj : j < N)
    {a : Vtx} (ha : a.1 < 2) : edge K N a (k, slot K i j) = true ↔
      a = (0, 0, 0) ∨ a = (1, i, 0) ∨ K i j = true ∧ a = (1, j, 0) := by
  obtain ⟨l, p, q⟩ := a
  have hl : l = 0 ∨ l = 1 := by simp only at ha; omega
  rw [edge_hub ha, valid_slot hK (k := k) (by tauto) hi hj]
  rcases slot_or (K := K) i j with hs | ⟨h, hs, -⟩ <;> rw [hs] <;>
    rcases hl with rfl | rfl <;> rcases hk with rfl | ⟨rfl, hk⟩ <;>
    simp [hubs, *] <;> tauto

private theorem hub_cell {k i j : ℕ} (hk : k = 6 ∨ k = 3 ∧ i ≠ j) (hi : i < N) (hj : j < N)
    {a : Vtx} (ha : a.1 < 2) :
    edge K N a (k, i, j) = true ↔ a = (0, 0, 0) ∨ a = (1, i, 0) := by
  obtain ⟨l, p, q⟩ := a
  have hl : l = 0 ∨ l = 1 := by simp only at ha; omega
  rw [edge_hub ha, (valid_cell (by tauto : k = 3 ∨ k = 6)).mpr ⟨hi, hj⟩]
  rcases hl with rfl | rfl <;> rcases hk with rfl | ⟨rfl, hk⟩ <;> simp [hubs, *] <;> tauto

include hK in
private theorem hub_diag {k i : ℕ} (hk : k = 3 ∨ k = 5) (hi : i < N) {a : Vtx} (ha : a.1 < 2) :
    edge K N a (k, i, i) = true ↔
      a = (0, 0, 0) ∨ a = (0, 1, 0) ∨ a = (0, 2, 0) ∨ a = (1, i, 0) := by
  obtain ⟨l, p, q⟩ := a
  have hv : valid K N (k, i, i) = true := by
    rcases hk with rfl | rfl
    · exact (valid_cell (by simp)).mpr ⟨hi, hi⟩
    · exact valid_diag hK (by simp) hi
  have hl : l = 0 ∨ l = 1 := by simp only at ha; omega
  rw [edge_hub ha, hv]
  rcases hl with rfl | rfl <;> rcases hk with rfl | rfl <;> simp [hubs] <;> tauto

private theorem hub_group {k g : ℕ} (hk : k = 4 ∨ k = 7) (hg : 3 * g < N) {a : Vtx}
    (ha : a.1 < 2) : edge K N a (k, g, 0) = true ↔
      a = (0, 0, 0) ∨ a = (0, 1, 0) ∨ a = (0, 2, 0) := by
  obtain ⟨l, p, q⟩ := a
  have hl : l = 0 ∨ l = 1 := by simp only at ha; omega
  rw [edge_hub ha, (valid_group hk).mpr ⟨hg, rfl⟩]
  rcases hl with rfl | rfl <;> rcases hk with rfl | rfl <;> simp [hubs] <;> tauto

end Neighbours

/-! ### An edge partition gives a choice -/

private theorem xor_of_unique {α : Type} {P : α → Prop} {a b : α} (h : ∃! x, P x)
    (h' : ∀ x, P x → x = a ∨ x = b) (hab : a ≠ b) : P a ↔ ¬P b := by
  obtain ⟨x, hx, hu⟩ := h
  refine ⟨fun ha hb => hab ((hu a ha).trans (hu b hb).symm), fun hb => ?_⟩
  rcases h' x hx with rfl | rfl
  · exact hx
  · exact absurd hx hb

section Reading

variable {K : ℕ → ℕ → Bool} {N : ℕ} (hN : 3 ∣ N) (hK : ∀ i j, K i j = K j i)
  (hK' : ∀ i, K i i = false) {T : Vtx → Vtx → Vtx → Prop}
  (hT : Splits part (fun a b => edge K N a b = true) T)

include hT

private theorem splits_part {a b c : Vtx} (h : T a b c) :
    a.1 < 2 ∧ 2 ≤ b.1 ∧ part a = 0 ∧ part b = 1 ∧ part c = 2 := by
  have h₁ := edge_part (hT.edges h).1
  have h₂ := edge_part (hT.edges h).2.2
  have ha := @part_eq_zero a
  have hb := @part_eq_zero b
  omega

private theorem hub_unique {a a' b c : Vtx} (h : T a b c) (h' : T a' b c) : a = a' := by
  obtain ⟨-, -, -, hb, hc⟩ := splits_part hT h
  exact (hT.first (hT.edges h).2.2 hb hc).unique h h'

private theorem one_unique {a b b' c : Vtx} (h : T a b c) (h' : T a b' c) : b = b' := by
  obtain ⟨-, -, ha, -, hc⟩ := splits_part hT h
  exact (hT.second (hT.edges h).2.1 ha hc).unique h h'

private theorem two_unique {a b c c' : Vtx} (h : T a b c) (h' : T a b c') : c = c' := by
  obtain ⟨-, -, ha, hb, -⟩ := splits_part hT h
  exact (hT.third (hT.edges h).1 ha hb).unique h h'

private theorem exists_hub {b c : Vtx} {P : Vtx → Prop} (h : edge K N b c = true)
    (hb : part b = 1) (hc : part c = 2) (hP : ∀ a : Vtx, a.1 < 2 → edge K N a b = true →
      edge K N a c = true → P a) : ∃ a, T a b c ∧ P a := by
  obtain ⟨a, ha, -⟩ := hT.first h hb hc
  exact ⟨a, ha, hP a (splits_part hT ha).1 (hT.edges ha).1 (hT.edges ha).2.1⟩

-- Which edges of a cycle lie in a triangle with the hub `(0, 0, 0)`.

include hK in
private theorem read_six {i j : ℕ} (hi : i < N) (hj : j < N) :
    T (0, 0, 0) (2, slot K i (next N j)) (6, i, next N j) ↔
      ¬T (0, 0, 0) (3, i, j) (6, i, next N j) :=
  xor_of_unique (hT.second (a := (0, 0, 0)) (c := (6, i, next N j))
    ((hub_cell (by simp) hi (next_lt hj) (by simp)).mpr (by simp)) rfl rfl)
    (fun _ hb => (edge_six hK hi hj).mp ⟨(splits_part hT hb).2.1, (hT.edges hb).2.2⟩) (by simp)

include hK in
private theorem read_three {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) :
    T (0, 0, 0) (3, i, j) (5, slot K i j) ↔ ¬T (0, 0, 0) (3, i, j) (6, i, next N j) :=
  xor_of_unique (hT.third (a := (0, 0, 0)) (b := (3, i, j))
    ((hub_cell (by simp [hij]) hi hj (by simp)).mpr (by simp)) rfl rfl)
    (fun _ hc => (edge_three hK hi hj hij).mp (hT.edges hc).2.2) (by simp)

include hK in
private theorem read_two {i j : ℕ} (hi : i < N) (hj : j < N) (hij : K i j = false) :
    T (0, 0, 0) (2, slot K i j) (6, i, j) ↔ ¬T (0, 0, 0) (2, slot K i j) (5, slot K i j) := by
  refine xor_of_unique (hT.third (a := (0, 0, 0)) (b := (2, slot K i j))
    ((hub_slot hK (by simp) hi hj (by simp)).mpr (by simp)) rfl rfl) (fun c hc => ?_) (by simp)
  have := (edge_two hK hi hj).mp (hT.edges hc).2.2
  simp only [hij, Bool.false_eq_true, false_and, or_false] at this
  exact this.symm

include hK in
private theorem read_five {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) (h : K i j = false) :
    T (0, 0, 0) (2, slot K i j) (5, slot K i j) ↔ ¬T (0, 0, 0) (3, i, j) (5, slot K i j) := by
  refine xor_of_unique (hT.second (a := (0, 0, 0)) (c := (5, slot K i j))
    ((hub_slot hK (by simp [hij]) hi hj (by simp)).mpr (by simp)) rfl rfl) (fun b hb => ?_)
    (by simp)
  have := (edge_five hK hi hj hij).mp ⟨(splits_part hT hb).2.1, (hT.edges hb).2.2⟩
  simpa only [h, Bool.false_eq_true, false_and, or_false] using this

include hN hK in
private theorem read_diag {i : ℕ} (hi : i < N) :
    T (0, 0, 0) (2, i, i) (5, i, i) ↔ T (0, 0, 0) (3, i, i) (6, i, next N i) := by
  have hr := rot_spec i
  -- The edges of the private hub `(1, i, 0)` at the two vertices of the cycle on the cube.
  obtain ⟨b, hb, -⟩ := hT.second (a := (1, i, 0)) (c := (5, i, i))
    ((hub_diag hK (by simp) hi (by simp)).mpr (by simp)) rfl rfl
  obtain ⟨c, hc, -⟩ := hT.third (a := (1, i, 0)) (b := (3, i, i))
    ((hub_diag hK (by simp) hi (by simp)).mpr (by simp)) rfl rfl
  have not_diag {k j : ℕ} (hk : k = 3 ∨ k = 5) (hj : j < N) (hij : j ≠ i) :
      ¬edge K N (1, i, 0) (k, j, j) = true := by
    rw [hub_diag hK hk hj (by simp)]
    simp [hij.symm]
  have not_group {k : ℕ} (hk : k = 4 ∨ k = 7) : ¬edge K N (1, i, 0) (k, i / 3, 0) = true := by
    rw [hub_group hk (by omega) (by simp)]
    simp
  have hb' : b = (2, i, i) ∨ b = (3, i, i) := by
    rcases (edge_five_self hN hK hi).mp ⟨(splits_part hT hb).2.1, (hT.edges hb).2.2⟩ with
      rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd (hT.edges hb).1 (not_diag (by simp) (rot_lt hN (rot_lt hN hi)) hr.2.2.1)
    · exact absurd (hT.edges hb).1 (not_group (by simp))
  have hc' : c = (5, i, i) ∨ c = (6, i, next N i) := by
    rcases (edge_three_self hN hK hi).mp (hT.edges hc).2.2 with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd (hT.edges hc).2.1 (not_diag (by simp) (rot_lt hN hi) hr.2.1)
    · exact absurd (hT.edges hc).2.1 (not_group (by simp))
  -- The hubs of the two edges of the cycle next to the cube.
  obtain ⟨a, ha, ha'⟩ : ∃ a, T a (2, i, i) (5, i, i) ∧ (a = (0, 0, 0) ∨ a = (1, i, 0)) := by
    have h₁ := edge_two (N := N) hK hi hi (c := (5, i, i))
    have h₂ {a : Vtx} (ha : a.1 < 2) := hub_slot (N := N) hK (k := 2) (by simp) hi hi ha
    simp only [slot_self] at h₁ h₂
    refine exists_hub hT (h₁.mpr (by simp)) rfl rfl fun a ha h _ => ?_
    have := (h₂ ha).mp h
    tauto
  obtain ⟨d, hd, hd'⟩ : ∃ a, T a (3, i, i) (6, i, next N i) ∧ (a = (0, 0, 0) ∨ a = (1, i, 0)) :=
    exists_hub hT ((edge_three_self hN hK hi).mpr (by simp)) rfl rfl fun a ha _ h =>
      (hub_cell (by simp) hi (next_lt hi) ha).mp h
  rcases hc' with rfl | rfl
  · have ha₀ := ha'.resolve_right (by rintro rfl; exact absurd (one_unique hT ha hc) (by simp))
    have hd₀ := hd'.resolve_right (by rintro rfl; exact absurd (two_unique hT hd hc) (by simp))
    exact iff_of_true (ha₀ ▸ ha) (hd₀ ▸ hd)
  · rcases hb' with rfl | rfl
    · exact iff_of_false (fun h => absurd (hub_unique hT h hb) (by simp))
        fun h => absurd (hub_unique hT h hc) (by simp)
    · exact absurd (two_unique hT hb hc) (by simp)

include hK in
private theorem read_shared {i j : ℕ} (hi : i < N) (hj : j < N) (hne : i ≠ j)
    (hij : K i j = true) :
    T (0, 0, 0) (2, slot K i j) (6, i, j) ↔ T (0, 0, 0) (3, i, j) (5, slot K i j) := by
  -- The hubs of the five edges at the two shared vertices.
  have h₂ (i j : ℕ) (hi : i < N) (hj : j < N) :
      ∃ a, T a (2, slot K i j) (6, i, j) ∧ (a = (0, 0, 0) ∨ a = (1, i, 0)) :=
    exists_hub hT ((edge_two hK hi hj).mpr (by simp)) rfl rfl fun a ha _ h =>
      (hub_cell (by simp) hi hj ha).mp h
  have h₅ (i j : ℕ) (hi : i < N) (hj : j < N) (hne : i ≠ j) :
      ∃ a, T a (3, i, j) (5, slot K i j) ∧ (a = (0, 0, 0) ∨ a = (1, i, 0)) :=
    exists_hub hT ((edge_three hK hi hj hne).mpr (by simp)) rfl rfl fun a ha h _ =>
      (hub_cell (by simp [hne]) hi hj ha).mp h
  obtain ⟨a, ha, ha'⟩ : ∃ a, T a (2, slot K i j) (5, slot K i j) ∧
      (a = (0, 0, 0) ∨ a = (1, i, 0) ∨ a = (1, j, 0)) :=
    exists_hub hT ((edge_two hK hi hj).mpr (by simp)) rfl rfl fun a ha h _ => by
      simpa [hij] using (hub_slot hK (by simp) hi hj ha).mp h
  obtain ⟨b, hb, hb'⟩ := h₂ i j hi hj
  obtain ⟨b₂, hb₂, hb₂'⟩ := h₂ j i hj hi
  obtain ⟨c, hc, hc'⟩ := h₅ i j hi hj hne
  obtain ⟨c₂, hc₂, hc₂'⟩ := h₅ j i hj hi (Ne.symm hne)
  rw [slot_comm hK hij] at hb₂ hc₂
  -- They differ at each of the two vertices.
  have at₂ {x y : Vtx} {z z' : Vtx} (hx : T x (2, slot K i j) z) (hy : T y (2, slot K i j) z')
      (hz : z ≠ z') : x ≠ y := fun hxy => hz (two_unique hT hx (hxy ▸ hy))
  have at₅ {x y : Vtx} {z z' : Vtx} (hx : T x z (5, slot K i j)) (hy : T y z' (5, slot K i j))
      (hz : z ≠ z') : x ≠ y := fun hxy => hz (one_unique hT hx (hxy ▸ hy))
  have hab := at₂ ha hb (by simp)
  have hab₂ := at₂ ha hb₂ (by simp)
  have hbb₂ := at₂ hb hb₂ (by simp [hne])
  have hac := at₅ ha hc (by simp)
  have hac₂ := at₅ ha hc₂ (by simp)
  have hcc₂ := at₅ hc hc₂ (by simp [hne])
  constructor <;> intro h₀
  · obtain rfl := hub_unique hT hb h₀
    obtain rfl := hb₂'.resolve_left hbb₂.symm
    obtain rfl := (ha'.resolve_left hab).resolve_right hab₂
    exact hc'.resolve_right hac.symm ▸ hc
  · obtain rfl := hub_unique hT hc h₀
    obtain rfl := hc₂'.resolve_left hcc₂.symm
    obtain rfl := (ha'.resolve_left hac).resolve_right hac₂
    exact hb'.resolve_right hab.symm ▸ hb

-- The edges from `(2, slot K i j)` to `(6, i, j)` of the cycle of `i` agree for all `j`.

include hN hK hK' in
private theorem read_next {i j : ℕ} (hi : i < N) (hj : j < N) :
    T (0, 0, 0) (2, slot K i (next N j)) (6, i, next N j) ↔
      T (0, 0, 0) (2, slot K i j) (6, i, j) := by
  rw [read_six hK hT hi hj]
  by_cases hij : i = j
  · subst hij
    rw [read_two hK hT hi hi (hK' i), slot_self, read_diag hN hK hT hi]
  · cases h : K i j
    · rw [read_two hK hT hi hj h, read_five hK hT hi hj hij h, read_three hK hT hi hj hij, not_not]
    · rw [read_shared hK hT hi hj hij h, read_three hK hT hi hj hij]

include hN hK hK' in
private theorem read_zero {i j : ℕ} (hi : i < N) (hj : j < N) :
    T (0, 0, 0) (2, slot K i j) (6, i, j) ↔ T (0, 0, 0) (2, slot K i 0) (6, i, 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := read_next hN hK hK' hT hi (show j < N by omega)
    rw [show next N j = j + 1 by simp only [next]; split_ifs <;> omega] at h
    rw [h, ih (by omega)]

-- The position `i` is chosen when these edges lie in triangles with the hub `(0, 0, 0)`.
include hN hK hK' in
private theorem choice_of_splits : ∃ X : ℕ → Prop,
    (∀ i < N, ∀ j < N, K i j = true → ¬(X i ∧ X j)) ∧
      ∀ i < N, X i ∨ X (rot i) ∨ X (rot (rot i)) := by
  refine ⟨fun i => T (0, 0, 0) (2, slot K i 0) (6, i, 0), fun i hi j hj h ⟨h₁, h₂⟩ => ?_,
    fun i hi => ?_⟩
  · replace h₁ := (read_zero hN hK hK' hT hi hj).mpr h₁
    replace h₂ := (read_zero hN hK hK' hT hj hi).mpr h₂
    rw [slot_comm hK h] at h₂
    have := two_unique hT h₁ h₂
    simp only [Prod.mk.injEq, true_and] at this
    rw [this.1, hK' j] at h
    exact Bool.false_ne_true h
  · -- The hub `(0, 0, 0)` joins the vertex of the group to a chosen position.
    obtain ⟨b, hb, -⟩ := hT.second (a := (0, 0, 0)) (c := (7, i / 3, 0))
      ((hub_group (by simp) (by omega) (by simp)).mpr (by simp)) rfl rfl
    have key : ∀ l < N, b = (3, l, l) → T (0, 0, 0) (2, slot K l 0) (6, l, 0) := by
      rintro l hl rfl
      rw [← read_zero hN hK hK' hT hl (next_lt hl), read_six hK hT hl hl]
      exact fun h => absurd (two_unique hT hb h) (by simp)
    exact ((edge_seven hN hi).mp ⟨(splits_part hT hb).2.1, (hT.edges hb).2.2⟩).imp (key i hi)
      (Or.imp (key _ (rot_lt hN hi)) (key _ (rot_lt hN (rot_lt hN hi))))

end Reading

/-! ### A choice gives an edge partition -/

-- For the chosen positions `X`, the hub of the triangle on the edge from `b` to `c`, where `b` is
-- in the part `1` and `c` in the part `2`.
private def tint (K : ℕ → ℕ → Bool) (X : ℕ → Bool) (b c : Vtx) : Vtx :=
  if b.1 = 2 then
    if c.1 = 5 then
      if X b.2.1 then (1, b.2.1, 0)
      else if K b.2.1 b.2.2 && X b.2.2 then (1, b.2.2, 0) else (0, 0, 0)
    else if X c.2.1 then (0, 0, 0) else (1, c.2.1, 0)
  else if b.1 = 3 then
    if c.1 = 6 then if X b.2.1 then (1, b.2.1, 0) else (0, 0, 0)
    else if c.1 = 7 then
      if X b.2.1 then (0, 0, 0) else if X (rot (rot b.2.1)) then (0, 2, 0) else (0, 1, 0)
    else if b.2.1 = b.2.2 then
      if c.2.1 = b.2.1 then if X b.2.1 then (0, 1, 0) else (1, b.2.1, 0)
      else if X (rot (rot b.2.1)) then (0, 1, 0) else (0, 2, 0)
    else if X b.2.1 then (0, 0, 0) else (1, b.2.1, 0)
  else if X c.2.1 then (0, 0, 0) else if X (rot (rot c.2.1)) then (0, 1, 0) else (0, 2, 0)

-- `f` maps the neighbours of a vertex one to one onto its hubs.
private structure Star (nbr hub : Vtx → Prop) (f : Vtx → Vtx) : Prop where
  maps : ∀ c, nbr c → hub (f c)
  one : ∀ a : Vtx, a.1 < 2 → hub a → ∃! c, nbr c ∧ f c = a

private theorem star {nbr hub : Vtx → Prop} (L H : List Vtx) {f : Vtx → Vtx}
    (hL : ∀ c, nbr c ↔ c ∈ L) (hH : ∀ a : Vtx, a.1 < 2 → (hub a ↔ a ∈ H))
    (h : (∀ a ∈ L.map f, a.1 < 2 ∧ a ∈ H) ∧ (∀ a ∈ H, a ∈ L.map f) ∧ (L.map f).Nodup) :
    Star nbr hub f := by
  refine ⟨fun c hc => ?_, fun a ha ha' => ?_⟩
  · have := h.1 (f c) (List.mem_map_of_mem ((hL c).mp hc))
    exact (hH _ this.1).mpr this.2
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (h.2.1 a ((hH a ha).mp ha'))
    refine ⟨c, ⟨(hL c).mpr hc, rfl⟩, fun d hd => ?_⟩
    exact List.inj_on_of_nodup_map h.2.2 ((hL d).mp hd.1) hc hd.2

-- Exactly one of three truth values is true.
private def ExactlyOne (a b c : Bool) : Prop :=
  a = true ∧ b = false ∧ c = false ∨ a = false ∧ b = true ∧ c = false ∨
    a = false ∧ b = false ∧ c = true

section Writing

variable {K : ℕ → ℕ → Bool} {N : ℕ} (hN : 3 ∣ N) (hK : ∀ i j, K i j = K j i)
  (hK' : ∀ i, K i i = false) {X : ℕ → Bool}
  (hX : ∀ i < N, ∀ j < N, K i j = true → ¬(X i = true ∧ X j = true))
  (hX' : ∀ i < N, ExactlyOne (X i) (X (rot i)) (X (rot (rot i))))

include hK hX in
private theorem tint_slot {i j : ℕ} (hi : i < N) (hj : j < N) :
    tint K X (2, slot K i j) (5, slot K i j) =
      if X i then (1, i, 0) else if K i j && X j then (1, j, 0) else (0, 0, 0) := by
  have h := hX i hi j hj
  have h' := hK j i
  rcases slot_or (K := K) i j with hs | ⟨hij, hs, -⟩ <;> rw [hs]
  · simp [tint]
  · cases hi' : X i <;> cases hj' : X j <;> simp_all [tint]

include hK hK' hX in
private theorem star_two {i j : ℕ} (hi : i < N) (hj : j < N) :
    Star (fun c => edge K N (2, slot K i j) c = true) (fun a => edge K N a (2, slot K i j) = true)
      (tint K X (2, slot K i j)) := by
  have hs := tint_slot hK hX hi hj
  have hX := hX i hi j hj
  cases hij : K i j
  · refine star [(5, slot K i j), (6, i, j)] [(0, 0, 0), (1, i, 0)]
      (fun c => by rw [edge_two hK hi hj]; simp [hij])
      (fun a ha => by rw [hub_slot hK (by simp) hi hj ha]; simp [hij]) ?_
    simp only [List.map_cons, List.map_nil, hs, hij]
    simp only [tint]
    cases X i <;> simp
  · have hne : i ≠ j := by
      rintro rfl
      exact Bool.false_ne_true ((hK' i).symm.trans hij)
    refine star [(5, slot K i j), (6, i, j), (6, j, i)] [(0, 0, 0), (1, i, 0), (1, j, 0)]
      (fun c => by rw [edge_two hK hi hj]; simp [hij])
      (fun a ha => by rw [hub_slot hK (by simp) hi hj ha]; simp [hij]) ?_
    simp only [List.map_cons, List.map_nil, hs, hij]
    simp only [tint]
    cases hXi : X i <;> cases hXj : X j <;> simp_all [hne.symm]

include hK in
private theorem star_three {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) :
    Star (fun c => edge K N (3, i, j) c = true) (fun a => edge K N a (3, i, j) = true)
      (tint K X (3, i, j)) := by
  refine star [(5, slot K i j), (6, i, next N j)] [(0, 0, 0), (1, i, 0)]
    (fun c => by rw [edge_three hK hi hj hij]; simp)
    (fun a ha => by rw [hub_cell (by simp [hij]) hi hj ha]; simp) ?_
  simp only [List.map_cons, List.map_nil, tint]
  cases X i <;> simp [hij]

include hN hK hX' in
private theorem star_three_self {i : ℕ} (hi : i < N) :
    Star (fun c => edge K N (3, i, i) c = true) (fun a => edge K N a (3, i, i) = true)
      (tint K X (3, i, i)) := by
  refine star [(5, i, i), (6, i, next N i), (5, rot i, rot i), (7, i / 3, 0)]
    [(0, 0, 0), (0, 1, 0), (0, 2, 0), (1, i, 0)]
    (fun c => by rw [edge_three_self hN hK hi]; simp)
    (fun a ha => by rw [hub_diag hK (by simp) hi ha]; simp) ?_
  simp only [List.map_cons, List.map_nil, tint]
  rcases hX' i hi with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;> simp [h₁, h₃, rot_spec i]

include hN hK hX' in
private theorem star_four {i : ℕ} (hi : i < N) :
    Star (fun c => edge K N (4, i / 3, 0) c = true) (fun a => edge K N a (4, i / 3, 0) = true)
      (tint K X (4, i / 3, 0)) := by
  refine star [(5, i, i), (5, rot i, rot i), (5, rot (rot i), rot (rot i))]
    [(0, 0, 0), (0, 1, 0), (0, 2, 0)] (fun c => by rw [edge_four hN hK hi]; simp)
    (fun a ha => by rw [hub_group (by simp) (by omega) ha]; simp) ?_
  simp only [List.map_cons, List.map_nil, tint]
  rcases hX' i hi with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
    simp [h₁, h₂, h₃, rot_spec i]

include hK hX in
private theorem star_five {i j : ℕ} (hi : i < N) (hj : j < N) (hne : i ≠ j) :
    Star (fun b => 2 ≤ b.1 ∧ edge K N b (5, slot K i j) = true)
      (fun a => edge K N a (5, slot K i j) = true) (fun b => tint K X b (5, slot K i j)) := by
  have hs := tint_slot hK hX hi hj
  have hX := hX i hi j hj
  cases hij : K i j
  · refine star [(2, slot K i j), (3, i, j)] [(0, 0, 0), (1, i, 0)]
      (fun b => by rw [edge_five hK hi hj hne]; simp [hij])
      (fun a ha => by rw [hub_slot hK (by simp [hne]) hi hj ha]; simp [hij]) ?_
    simp only [List.map_cons, List.map_nil, hs, hij]
    simp only [tint]
    cases X i <;> simp [hne]
  · refine star [(2, slot K i j), (3, i, j), (3, j, i)] [(0, 0, 0), (1, i, 0), (1, j, 0)]
      (fun b => by rw [edge_five hK hi hj hne]; simp [hij])
      (fun a ha => by rw [hub_slot hK (by simp [hne]) hi hj ha]; simp [hij]) ?_
    simp only [List.map_cons, List.map_nil, hs, hij]
    simp only [tint]
    cases hXi : X i <;> cases hXj : X j <;> simp_all [hne.symm]

include hN hK hX' in
private theorem star_five_self {i : ℕ} (hi : i < N) :
    Star (fun b => 2 ≤ b.1 ∧ edge K N b (5, i, i) = true) (fun a => edge K N a (5, i, i) = true)
      (fun b => tint K X b (5, i, i)) := by
  have hr := rot_spec i
  refine star [(2, i, i), (3, i, i), (3, rot (rot i), rot (rot i)), (4, i / 3, 0)]
    [(0, 0, 0), (0, 1, 0), (0, 2, 0), (1, i, 0)]
    (fun b => by rw [edge_five_self hN hK hi]; simp)
    (fun a ha => by rw [hub_diag hK (by simp) hi ha]; simp) ?_
  simp only [List.map_cons, List.map_nil, tint]
  rcases hX' i hi with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
    simp [h₁, h₂, h₃, hr, hr.2.2.1.symm]

include hK in
private theorem star_six {i j : ℕ} (hi : i < N) (hj : j < N) :
    Star (fun b => 2 ≤ b.1 ∧ edge K N b (6, i, next N j) = true)
      (fun a => edge K N a (6, i, next N j) = true) (fun b => tint K X b (6, i, next N j)) := by
  refine star [(2, slot K i (next N j)), (3, i, j)] [(0, 0, 0), (1, i, 0)]
    (fun b => by rw [edge_six hK hi hj]; simp)
    (fun a ha => by rw [hub_cell (by simp) hi (next_lt hj) ha]; simp) ?_
  simp only [List.map_cons, List.map_nil, tint]
  cases X i <;> simp

include hN hX' in
private theorem star_seven {i : ℕ} (hi : i < N) :
    Star (fun b => 2 ≤ b.1 ∧ edge K N b (7, i / 3, 0) = true)
      (fun a => edge K N a (7, i / 3, 0) = true) (fun b => tint K X b (7, i / 3, 0)) := by
  refine star [(3, i, i), (3, rot i, rot i), (3, rot (rot i), rot (rot i))]
    [(0, 0, 0), (0, 1, 0), (0, 2, 0)] (fun b => by rw [edge_seven hN hi]; simp)
    (fun a ha => by rw [hub_group (by simp) (by omega) ha]; simp) ?_
  simp only [List.map_cons, List.map_nil, tint]
  rcases hX' i hi with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
    simp [h₁, h₂, h₃, rot_spec i]

include hN hK hK' hX hX' in
private theorem star_part_one {b : Vtx} (hb : part b = 1) (hv : valid K N b = true) :
    Star (fun c => edge K N b c = true) (fun a => edge K N a b = true) (tint K X b) := by
  obtain ⟨k, i, j⟩ := b
  have hk : k = 2 ∨ k = 3 ∨ k = 4 := by
    simp only [part] at hb
    split_ifs at hb <;> omega
  rcases hk with rfl | rfl | rfl
  · obtain ⟨⟨hi, hj⟩, h⟩ : (i < N ∧ j < N) ∧ slot K i j = (i, j) := by
      simpa [valid, same_iff] using hv
    simpa only [h] using star_two hK hK' hX hi hj
  · obtain ⟨hi, hj⟩ := (valid_cell (by simp)).mp hv
    by_cases hij : i = j
    · subst hij
      exact star_three_self hN hK hX' hi
    · exact star_three hK hi hj hij
  · obtain ⟨hi, rfl⟩ := (valid_group (by simp)).mp hv
    simpa using star_four hN hK hX' hi

include hN hK hX hX' in
private theorem star_part_two {c : Vtx} (hc : part c = 2) (hv : valid K N c = true) :
    Star (fun b => 2 ≤ b.1 ∧ edge K N b c = true) (fun a => edge K N a c = true)
      (fun b => tint K X b c) := by
  obtain ⟨k, i, j⟩ := c
  have hk : k = 5 ∨ k = 6 ∨ k = 7 := by
    by_contra hk
    simp only [part] at hc
    split_ifs at hc <;>
      simp [valid, show k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 ∧ k ≠ 5 ∧ k ≠ 6 ∧ k ≠ 7 by omega] at hv
  rcases hk with rfl | rfl | rfl
  · obtain ⟨⟨hi, hj⟩, h⟩ : (i < N ∧ j < N) ∧ slot K i j = (i, j) := by
      simpa [valid, same_iff] using hv
    by_cases hij : i = j
    · subst hij
      exact star_five_self hN hK hX' hi
    · simpa only [h] using star_five hK hX hi hj hij
  · obtain ⟨hi, hj⟩ := (valid_cell (by simp)).mp hv
    obtain ⟨j', hj', rfl⟩ := next_surj hj
    exact star_six hK hi hj'
  · obtain ⟨hi, rfl⟩ := (valid_group (by simp)).mp hv
    simpa using star_seven hN hX' hi

include hN hK hK' hX hX' in
private theorem splits_of_choice : Splits part (fun a b => edge K N a b = true)
    fun a b c => 2 ≤ b.1 ∧ edge K N b c = true ∧ tint K X b c = a := by
  have hvalid {a b : Vtx} (h : edge K N a b = true) : valid K N b = true := by
    simp only [edge, Bool.and_eq_true] at h
    exact h.1
  have two_le {b : Vtx} (hb : part b = 1) : 2 ≤ b.1 := by
    have := @part_eq_zero b
    omega
  refine ⟨?_, fun {a b} h ha hb => ?_, fun {a c} h ha hc => ?_, fun {b c} h hb hc => ?_⟩
  · rintro a b c ⟨hb, h, rfl⟩
    have hp := edge_part h
    have hb' := @part_eq_zero b
    have hv := (edge_iff hb).mp h
    exact ⟨(star_part_one hN hK hK' hX hX' (by omega) hv.1).maps c h,
      (star_part_two hN hK hX hX' (by omega) hv.2.1).maps b ⟨hb, h⟩, h⟩
  · simpa [two_le hb] using
      (star_part_one hN hK hK' hX hX' hb (hvalid h)).one a (part_eq_zero.mp ha) h
  · simpa [and_assoc] using
      (star_part_two hN hK hX hX' hc (hvalid h)).one a (part_eq_zero.mp ha) h
  · exact ⟨_, ⟨two_le hb, h, rfl⟩, fun a h => h.2.2.symm⟩

end Writing

/-! ### Choosing a true literal in each clause -/

section Formula

open Cslib.Logic.LegacyPL
open MonotoneThreeSat (MonotoneThreeSatInstance MonotoneThreeSatFeasible)

-- The literals of a formula with three literals in each clause, numbered clause by clause.
private def lit (φ : CNF) (i : ℕ) : ℕ × Bool := (φ.getD (i / 3) []).getD (i % 3) (0, false)

-- The literals at the positions `i` and `j` are complementary.
private def conflict (φ : CNF) (i j : ℕ) : Bool :=
  decide ((lit φ i).1 = (lit φ j).1) && ((lit φ i).2 ^^ (lit φ j).2)

private theorem conflict_comm (φ : CNF) (i j : ℕ) : conflict φ i j = conflict φ j i := by
  simp only [conflict, eq_comm (a := (lit φ i).1), Bool.xor_comm (lit φ i).2]

private theorem conflict_self (φ : CNF) (i : ℕ) : conflict φ i i = false := by simp [conflict]

private theorem conflict_iff {φ : CNF} {i j : ℕ} : conflict φ i j = true ↔
    (lit φ i).1 = (lit φ j).1 ∧ (lit φ i).2 ≠ (lit φ j).2 := by
  simp [conflict]

variable {φ : CNF} (hφ : ∀ c ∈ φ, c.length = 3)

include hφ in
private theorem lit_mem {i : ℕ} (hi : i < 3 * φ.length) :
    ∃ h : i / 3 < φ.length, lit φ i ∈ φ[i / 3] := by
  have h : i / 3 < φ.length := by omega
  refine ⟨h, ?_⟩
  have h₃ := hφ _ (List.getElem_mem h)
  rw [lit, List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

include hφ in
private theorem choice_of_satisfies {v : ℕ → Bool} (hv : φ.Satisfies v) : ∃ X : ℕ → Bool,
    (∀ i < 3 * φ.length, ∀ j < 3 * φ.length, conflict φ i j = true → ¬(X i = true ∧ X j = true)) ∧
      ∀ i < 3 * φ.length, ExactlyOne (X i) (X (rot i)) (X (rot (rot i))) := by
  -- The position of a true literal of each clause.
  have hex : ∀ g, ∃ i, g < φ.length → i / 3 = g ∧ v (lit φ i).1 = (lit φ i).2 := by
    intro g
    by_cases hg : g < φ.length
    · obtain ⟨l, hl, hvl⟩ := CNFClause.satisfies_def.mp
        (CNF.satisfies_def.mp hv _ (List.getElem_mem hg))
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
      have h₃ := hφ _ (List.getElem_mem hg)
      refine ⟨3 * g + k, fun _ => ⟨by omega, ?_⟩⟩
      have e : lit φ (3 * g + k) = φ[g][k] := by
        simp only [lit, show (3 * g + k) / 3 = g by omega, show (3 * g + k) % 3 = k by omega]
        rw [List.getD_eq_getElem _ _ hg, List.getD_eq_getElem _ _ hk]
      rwa [e]
    · exact ⟨0, fun h => absurd h hg⟩
  choose pick hpick using hex
  refine ⟨fun i => decide (i = pick (i / 3)), fun i hi j hj h ⟨h₁, h₂⟩ => ?_, fun i hi => ?_⟩
  · have ht {i : ℕ} (hi : i < 3 * φ.length) (h : i = pick (i / 3)) :
        v (lit φ i).1 = (lit φ i).2 := by
      have := (hpick (i / 3) (by omega)).2
      rwa [← h] at this
    rw [conflict_iff] at h
    exact h.2 (by rw [← ht hi (by simpa using h₁), ← ht hj (by simpa using h₂), h.1])
  · have hr := rot_spec i
    have hp := hpick (i / 3) (by omega)
    simp only [ExactlyOne, hr.1, hr.2.2.2.1, decide_eq_true_eq, decide_eq_false_iff_not]
    rcases eq_of_div hp.1 with h | h | h <;> rw [h] <;> simp [hr, hr.2.1.symm, hr.2.2.1.symm,
      hr.2.2.2.2.1.symm]

include hφ in
private theorem satisfies_of_choice {X : ℕ → Prop}
    (hX : ∀ i < 3 * φ.length, ∀ j < 3 * φ.length, conflict φ i j = true → ¬(X i ∧ X j))
    (hX' : ∀ i < 3 * φ.length, X i ∨ X (rot i) ∨ X (rot (rot i))) {n : ℕ}
    (hn : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) : MonotoneThreeSatFeasible (n, φ) := by
  classical
  let v : ℕ → Bool := fun x => decide (∃ i < 3 * φ.length, X i ∧ lit φ i = (x, true))
  refine ⟨(List.range n).map v, by simp, CNF.satisfies_def.mpr fun c hc => ?_⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_iff_getElem.mp hc
  have key {i : ℕ} (hi : i < 3 * φ.length) (hig : i / 3 = g) (h : X i) :
      CNFClause.Satisfies (fun x => ((List.range n).map v).getD x false) φ[g] := by
    subst hig
    obtain ⟨_, hl⟩ := lit_mem hφ hi
    refine CNFClause.satisfies_def.mpr ⟨lit φ i, hl, ?_⟩
    have hln := hn _ hc _ hl
    rw [List.getD_eq_getElem _ _ (by simpa using hln)]
    simp only [List.getElem_map, List.getElem_range, v]
    cases hb : (lit φ i).2
    · rw [decide_eq_false_iff_not]
      rintro ⟨j, hj, hXj, hlj⟩
      exact hX i hi j hj (conflict_iff.mpr ⟨by rw [hlj], by rw [hlj, hb]; simp⟩) ⟨h, hXj⟩
    · exact decide_eq_true ⟨i, hi, h, Prod.ext rfl hb⟩
  have hr := rot_spec (3 * g)
  have hN : 3 ∣ 3 * φ.length := ⟨_, rfl⟩
  have hg' : 3 * g < 3 * φ.length := Nat.mul_lt_mul_of_pos_left hg (by omega)
  rcases hX' (3 * g) hg' with h | h | h
  · exact key hg' (by omega) h
  · exact key (rot_lt hN hg') (by omega) h
  · exact key (rot_lt hN (rot_lt hN hg')) (by omega) h

/-! ### The instance of a formula -/

-- The number of a vertex in the instance.
private def number (v : Vtx) : ℕ := Nat.pair v.1 (Nat.pair v.2.1 v.2.2)

private theorem number_injective : Function.Injective number := fun a b h => by
  simp only [number, Nat.pair_eq_pair] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

-- A list of triples that contains every vertex.
private def cells (N : ℕ) : List Vtx :=
  List.range 8 ×ˢ (List.range (N + 3) ×ˢ List.range (N + 3))

private theorem mem_cells {N : ℕ} {v : Vtx} :
    v ∈ cells N ↔ v.1 < 8 ∧ v.2.1 < N + 3 ∧ v.2.2 < N + 3 := by
  obtain ⟨k, i, j⟩ := v
  simp [cells]

private theorem number_lt {N : ℕ} {v : Vtx} (h : v ∈ cells N) :
    number v < number (8, N + 3, N + 3) := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_cells.mp h
  exact (Nat.pair_lt_pair_left _ h₁).trans (Nat.pair_lt_pair_right _
    ((Nat.pair_lt_pair_left _ h₂).trans (Nat.pair_lt_pair_right _ h₃)))

private def edges (K : ℕ → ℕ → Bool) (N : ℕ) : List (Vtx × Vtx) :=
  (cells N ×ˢ cells N).filter fun e => edge K N e.1 e.2

private theorem mem_edges {K : ℕ → ℕ → Bool} {N : ℕ} {a b : Vtx} :
    (a, b) ∈ edges K N ↔ edge K N a b = true := by
  have hv {v : Vtx} (h : valid K N v = true) : v ∈ cells N := by
    rw [mem_cells]
    simp only [valid, Bool.or_eq_true, decide_eq_true_eq] at h
    split_ifs at h with hk
    · simp at h
      omega
    · simp at h
      omega
  rw [edges, List.mem_filter, and_iff_right_iff_imp]
  refine fun (h : edge K N a b = true) => List.pair_mem_product.mpr ?_
  by_cases ha : a.1 < 2
  · obtain ⟨hb, hh⟩ := (edge_hub ha).mp h
    have hb' := hv hb
    refine ⟨?_, hb'⟩
    rw [mem_cells] at hb' ⊢
    simp only [hubs, Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨h₀, hh⟩ := hh
    split_ifs at hh with hk <;> simp at hh <;> omega
  · have := (edge_iff (by omega)).mp h
    exact ⟨hv this.1, hv this.2.1⟩

-- The instance of a formula with three literals in each clause: its positions are those of the
-- literals, and complementary literals conflict.
private def target (φ : CNF) : EdgePartitionIntoTrianglesInstance :=
  numbered number (number (8, 3 * φ.length + 3, 3 * φ.length + 3))
    (edges (conflict φ) (3 * φ.length))

private theorem target_correct {n : ℕ} (h : MonotoneThreeSat.WellFormed (n, φ)) :
    WellFormed (target φ) ∧
      (MonotoneThreeSatFeasible (n, φ) ↔ EdgePartitionIntoTrianglesFeasible (target φ)) := by
  have hφ : ∀ c ∈ φ, c.length = 3 := fun c hc => (h c hc).1
  have hN : 3 ∣ 3 * φ.length := ⟨_, rfl⟩
  have hpart : ∀ e ∈ edges (conflict φ) (3 * φ.length), part e.1 < part e.2 ∧ part e.2 < 3 :=
    fun e he => edge_part (mem_edges.mp he)
  have hn : ∀ e ∈ edges (conflict φ) (3 * φ.length),
      number e.1 < number (8, 3 * φ.length + 3, 3 * φ.length + 3) ∧
        number e.2 < number (8, 3 * φ.length + 3, 3 * φ.length + 3) := fun e he => by
    have he' := List.pair_mem_product.mp (List.mem_of_mem_filter he)
    exact ⟨number_lt he'.1, number_lt he'.2⟩
  have hcells : (cells (3 * φ.length)).Nodup :=
    List.nodup_range.product (List.nodup_range.product List.nodup_range)
  have hnd : (edges (conflict φ) (3 * φ.length)).Nodup := (hcells.product hcells).filter _
  refine ⟨⟨numbered_wellFormed number_injective hn hpart hnd,
    numbered_cliqueFree number_injective hpart⟩, ?_⟩
  rw [target, numbered_feasible number_injective hn hpart]
  simp only [mem_edges]
  constructor
  · rintro ⟨a, -, ha⟩
    obtain ⟨X, hX, hX'⟩ := choice_of_satisfies hφ ha
    exact ⟨_, splits_of_choice hN (conflict_comm φ) (conflict_self φ) hX hX'⟩
  · rintro ⟨T, hT⟩
    obtain ⟨X, hX, hX'⟩ := choice_of_splits hN (conflict_comm φ) (conflict_self φ) hT
    exact satisfies_of_choice hφ hX hX' fun c hc => (h c hc).2.1

-- No element of `l` passes the test `p`.
private def noneOf {α : Type} (p : α → Bool) (l : List α) : Bool :=
  decide ((l.filter p).length = 0)

private theorem noneOf_iff {α : Type} {p : α → Bool} {l : List α} :
    noneOf p l = true ↔ ∀ a ∈ l, p a = false := by
  simp [noneOf, List.filter_eq_nil_iff]

-- The test that an instance of MONOTONE 3-SAT is well formed.
private def wellFormed (i : MonotoneThreeSatInstance) : Bool :=
  noneOf (fun c => !(decide (c.length = 3) && noneOf (fun l => !decide (l.1 < i.1)) c &&
    (noneOf (fun l => !l.2) c || noneOf (fun l => l.2) c))) i.2

private theorem wellFormed_iff {i : MonotoneThreeSatInstance} :
    wellFormed i = true ↔ MonotoneThreeSat.WellFormed i := by
  simp only [wellFormed, noneOf_iff, MonotoneThreeSat.WellFormed, Bool.not_eq_eq_eq_not,
    Bool.not_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

-- The reduction from MONOTONE 3-SAT. Malformed formulas go to an instance with a loop, which is
-- malformed.
private def toInstance (i : MonotoneThreeSatInstance) : EdgePartitionIntoTrianglesInstance :=
  if wellFormed i then target i.2 else (0, [(0, 0)])

private theorem toInstance_correct (i : MonotoneThreeSatInstance) :
    (MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSatFeasible i) ↔
      (WellFormed (toInstance i) ∧ EdgePartitionIntoTrianglesFeasible (toInstance i)) := by
  by_cases hi : wellFormed i = true
  · have hw := wellFormed_iff.mp hi
    have ht := target_correct hw
    simp only [toInstance, hi, ite_true, hw, ht.1, true_and]
    exact ht.2
  · simp only [toInstance, hi, wellFormed_iff.symm]
    simp [WellFormed, EdgePartitionIntoTriangles.WellFormed]

end Formula

/-! ### The reduction is polynomial-time -/

section PolyTime

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Logic.LegacyPL
open MonotoneThreeSat (MonotoneThreeSatInstance monotoneThreeSatDec)

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp PolyRaw.natEq

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp PolyRaw.natLt

private theorem rawAnd {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => p a && q a := PolyRaw.boolOp and hp hq

private theorem rawOr {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => p a || q a := PolyRaw.boolOp or hp hq

private theorem rawXor {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => p a ^^ q a := PolyRaw.boolOp xor hp hq

private theorem rawNot {p : α → Bool} (hp : PolyRaw p) : PolyRaw fun a => !p a :=
  PolyRaw.boolOp (fun b _ => !b) hp hp

private theorem rawFst {f : α → β × γ} (hf : PolyRaw f) : PolyRaw fun a => (f a).1 :=
  hf.comp PolyRaw.fst

private theorem rawSnd {f : α → β × γ} (hf : PolyRaw f) : PolyRaw fun a => (f a).2 :=
  hf.comp PolyRaw.snd

private theorem rawLength {l : α → List β} (hl : PolyRaw l) : PolyRaw fun a => (l a).length :=
  hl.comp PolyRaw.length

private theorem rawFilter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).filter (p a) :=
  (PolyRaw.listFlatMap (f := fun a b => if p a b then [b] else []) hl
    (hp.ite (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun a => by
      induction l a with
      | nil => rfl
      | cons b l ih => cases h : p a b <;> simp [h, ih]

private theorem rawNoneOf {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => noneOf (p a) (l a) :=
  rawEq (rawLength (rawFilter hl hp)) (PolyRaw.const 0)

private theorem rawProduct {l : α → List β} {m : α → List γ} (hl : PolyRaw l) (hm : PolyRaw m) :
    PolyRaw fun a => l a ×ˢ m a :=
  PolyRaw.listFlatMap (f := fun a b => (m a).map (Prod.mk b)) hl
    (PolyRaw.listMap (f := fun q c => (q.2, c)) (PolyRaw.fst.comp hm)
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))

private theorem rawGetD (d : β) {l : α → List β} {i : α → ℕ} (hl : PolyRaw l) (hi : PolyRaw i) :
    PolyRaw fun a => (l a).getD (i a) d := by
  have hlast := PolyRaw.foldl (f := fun p : β × β => p.2) PolyRaw.snd Polynomial.X fun c l => by
    rw [Polynomial.eval_X]
    induction l generalizing c with
    | nil => simp [PolyRaw.encode_pair]; omega
    | cons b l ih =>
      refine (ih b).trans ?_
      simp [PolyRaw.encode_pair, PolyRaw.encode_cons]
  refine (((PolyRaw.const d).pair ((hl.pair hi).comp PolyRaw.dropTakeOne)).comp hlast).congr
    fun a => ?_
  by_cases h : i a < (l a).length
  · dsimp only
    rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem _ _ h]
    rfl
  · dsimp only
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt h), List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
    rfl

private theorem rawMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % g a := (hf.pair hg).comp BinaryNatArith.natMod_raw

-- Assembles a program from the combinators above.
local macro "raw" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact PolyRaw.const _ | apply rawFst | apply rawSnd | apply rawEq | apply rawLt
  | apply rawAnd | apply rawOr | apply rawXor | apply rawNot | apply PolyRaw.ite
  | apply PolyRaw.natAdd | apply PolyRaw.natSub | apply PolyRaw.natMul | apply PolyRaw.natDiv
  | apply rawMod | apply rawLength | apply PolyRaw.pair)

private theorem rawLit {φ : α → CNF} {i : α → ℕ} (hφ : PolyRaw φ) (hi : PolyRaw i) :
    PolyRaw fun a => lit (φ a) (i a) := by
  unfold lit
  exact rawGetD _ (rawGetD _ hφ (by raw)) (by raw)

private theorem rawConflict {φ : α → CNF} {i j : α → ℕ} (hφ : PolyRaw φ) (hi : PolyRaw i)
    (hj : PolyRaw j) : PolyRaw fun a => conflict (φ a) (i a) (j a) := by
  have h₁ := rawLit hφ hi
  have h₂ := rawLit hφ hj
  unfold conflict
  raw

private theorem rawSame {p q : α → ℕ × ℕ} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => same (p a) (q a) := by
  unfold same
  raw

private theorem rawNext {n j : α → ℕ} (hn : PolyRaw n) (hj : PolyRaw j) :
    PolyRaw fun a => next (n a) (j a) := by
  have h : PolyRaw fun a => if decide (j a + 1 = n a) then 0 else j a + 1 := by raw
  exact h.congr fun a => by simp [next]

private theorem rawRot {i : α → ℕ} (hi : PolyRaw i) : PolyRaw fun a => rot (i a) := by
  have h : PolyRaw fun a => if decide (3 * (i a / 3) + 2 = i a) then i a - 2 else i a + 1 := by raw
  exact h.congr fun a => by simp [rot]

private theorem rawSlot {φ : α → CNF} {i j : α → ℕ} (hφ : PolyRaw φ) (hi : PolyRaw i)
    (hj : PolyRaw j) : PolyRaw fun a => slot (conflict (φ a)) (i a) (j a) := by
  have h := rawConflict hφ hi hj
  unfold slot
  raw

private theorem rawValid {φ : α → CNF} {v : α → Vtx} (hφ : PolyRaw φ) (hv : PolyRaw v) :
    PolyRaw fun a => valid (conflict (φ a)) (3 * (φ a).length) (v a) := by
  have h := rawSame (rawSlot hφ (rawFst (rawSnd hv)) (rawSnd (rawSnd hv))) (rawSnd hv)
  unfold valid
  raw

private theorem rawHubs {φ : α → CNF} {u v : α → Vtx} (hφ : PolyRaw φ) (hu : PolyRaw u)
    (hv : PolyRaw v) : PolyRaw fun a => hubs (conflict (φ a)) (u a) (v a) := by
  have h := rawConflict hφ (rawFst (rawSnd hv)) (rawSnd (rawSnd hv))
  unfold hubs
  raw

private theorem rawRims {φ : α → CNF} {u v : α → Vtx} (hφ : PolyRaw φ) (hu : PolyRaw u)
    (hv : PolyRaw v) :
    PolyRaw fun a => rims (conflict (φ a)) (3 * (φ a).length) (u a) (v a) := by
  have h₁ := rawSame (rawSnd hv) (rawSnd hu)
  have h₂ := rawSame (rawSnd hu) (rawSlot hφ (rawFst (rawSnd hv)) (rawSnd (rawSnd hv)))
  have h₃ := rawSame (rawSnd hv) (rawSlot hφ (rawFst (rawSnd hu)) (rawSnd (rawSnd hu)))
  have hr := rawRot (rawFst (rawSnd hu))
  have h₄ := rawSame (rawSnd hv) (hr.pair hr)
  have h₅ := rawSame (rawSnd hv) ((rawFst (rawSnd hu)).pair
    (rawNext ((PolyRaw.const 3).natMul (rawLength hφ)) (rawSnd (rawSnd hu))))
  unfold rims
  raw

private theorem rawEdge {φ : α → CNF} {u v : α → Vtx} (hφ : PolyRaw φ) (hu : PolyRaw u)
    (hv : PolyRaw v) :
    PolyRaw fun a => edge (conflict (φ a)) (3 * (φ a).length) (u a) (v a) := by
  have h₁ := rawValid hφ hv
  have h₂ := rawValid hφ hu
  have h₃ := rawHubs hφ hu hv
  have h₄ := rawRims hφ hu hv
  unfold edge
  raw

private theorem rawPair {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => Nat.pair (f a) (g a) :=
  ((rawLt hf hg).ite ((hg.natMul hg).natAdd hf) (((hf.natMul hf).natAdd hf).natAdd hg)).congr
    fun a => by simp [Nat.pair]

private theorem rawNumber {v : α → Vtx} (hv : PolyRaw v) : PolyRaw fun a => number (v a) :=
  rawPair (rawFst hv) (rawPair (rawFst (rawSnd hv)) (rawSnd (rawSnd hv)))

private theorem rawCells {φ : α → CNF} (hφ : PolyRaw φ) :
    PolyRaw fun a => cells (3 * (φ a).length) := by
  have hr : PolyRaw fun φ : CNF => List.range (3 * φ.length + 3) :=
    PolyRaw.range (((PolyRaw.const 3).natMul PolyRaw.length).natAdd (PolyRaw.const 3))
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 3) fun φ => by
        simpa using PolyRaw.length_le_encode_list φ
  exact rawProduct (PolyRaw.const _) (rawProduct (hφ.comp hr) (hφ.comp hr))

private theorem rawTarget {φ : α → CNF} (hφ : PolyRaw φ) : PolyRaw fun a => target (φ a) := by
  have hN := ((PolyRaw.const 3).natMul (rawLength hφ)).natAdd (PolyRaw.const 3)
  refine (rawNumber ((PolyRaw.const 8).pair (hN.pair hN))).pair (PolyRaw.listMap
    (f := fun _ (e : Vtx × Vtx) => (number e.1, number e.2)) (rawFilter
      (p := fun a (e : Vtx × Vtx) => edge (conflict (φ a)) (3 * (φ a).length) e.1 e.2)
      (rawProduct (rawCells hφ) (rawCells hφ)) ?_) ?_)
  · exact rawEdge (PolyRaw.fst.comp hφ) (rawFst PolyRaw.snd) (rawSnd PolyRaw.snd)
  · exact (rawNumber (rawFst PolyRaw.snd)).pair (rawNumber (rawSnd PolyRaw.snd))

private theorem rawToInstance : PolyRaw toInstance := by
  have hc : PolyRaw fun q : MonotoneThreeSatInstance × CNFClause => q.2 := PolyRaw.snd
  have hl : PolyRaw fun q : (MonotoneThreeSatInstance × CNFClause) × (ℕ × Bool) => q.2.2 :=
    rawSnd PolyRaw.snd
  have hw : PolyRaw wellFormed := by
    refine rawNoneOf (p := fun (i : MonotoneThreeSatInstance) (c : CNFClause) => _) PolyRaw.snd
      (rawNot (rawAnd (rawAnd (rawEq (rawLength hc) (PolyRaw.const 3)) ?_) (rawOr ?_ ?_)))
    · exact rawNoneOf (p := fun (q : MonotoneThreeSatInstance × CNFClause) (l : ℕ × Bool) =>
        !decide (l.1 < q.1.1)) hc (rawNot (rawLt (rawFst PolyRaw.snd)
          (rawFst (PolyRaw.fst.comp PolyRaw.fst))))
    · exact rawNoneOf (p := fun _ (l : ℕ × Bool) => !l.2) hc (rawNot hl)
    · exact rawNoneOf (p := fun _ (l : ℕ × Bool) => l.2) hc hl
  exact hw.ite (rawTarget PolyRaw.snd) (PolyRaw.const _)

/-- **SAT reduces to EDGE PARTITION INTO TRIANGLES for `K₄`-free graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1982), recording Holyer (1981); Colbourn (1984)
for tripartite graphs. -/
public theorem satDec_polyManyOneRed_edgePartitionIntoTrianglesK4Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec edgePartitionIntoTrianglesK4FreeDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim (0, [(0, 0)])
      toInstance), (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
            FrameLoop.polyDecodable_bool))))
        rawToInstance (0, [(0, 0)])).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none =>
    simp [monotoneThreeSatDec, edgePartitionIntoTrianglesK4FreeDec, hx, bitDecode_bitEncode,
      WellFormed, EdgePartitionIntoTriangles.WellFormed]
  | some i =>
    simp only [monotoneThreeSatDec, edgePartitionIntoTrianglesK4FreeDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (toInstance_correct i)

end PolyTime

end MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4Free

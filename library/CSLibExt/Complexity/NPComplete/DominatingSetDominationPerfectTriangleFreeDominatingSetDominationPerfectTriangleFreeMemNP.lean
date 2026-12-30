/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# DOMINATING SET on domination perfect triangle-free graphs belongs to NP

For a triangle-free graph, domination perfectness can be checked on configurations consisting
of an edge and two additional neighbors at each end. The verifier enumerates these configurations
on the edge endpoints. The certificate lists the endpoints and the vertices omitted from a
dominating set. Each omitted vertex has a selected neighbor, so the edge list bounds the number
of omissions even when the binary vertex count encodes many isolated vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFree

open DominatingSet Finset

-- Two neighbors on either side of an edge induce a six-vertex subgraph in a triangle-free graph.
private def Forks {V : Type*} (r : V → V → Prop) (u v a a' b b' : V) : Prop :=
  r u v ∧ r u a ∧ r u a' ∧ r v b ∧ r v b' ∧
    a ≠ a' ∧ b ≠ b' ∧ a ≠ v ∧ a' ≠ v ∧ b ≠ u ∧ b' ≠ u

private def Cross {V : Type*} (r : V → V → Prop) (a a' b b' : V) : Prop :=
  ¬ r a b ∧ r a b' ∧ r a' b

private def CrossChoice {V : Type*} (r : V → V → Prop) (a a' b b' : V) : Prop :=
  Cross r a a' b b' ∨ Cross r a' a b b' ∨ Cross r a a' b' b ∨ Cross r a' a b' b

private def ForkCondition {V : Type*} (r : V → V → Prop) : Prop :=
  ∀ u v a a' b b', Forks r u v a a' b b' → CrossChoice r a a' b b'

private def TriangleFree {V : Type*} (r : V → V → Prop) : Prop :=
  ∀ u v w, r u v → r v w → ¬ r u w

private theorem cliqueFree_iff_triangleFree {V : Type*} (G : SimpleGraph V) :
    G.CliqueFree 3 ↔ TriangleFree G.Adj := by
  classical
  constructor
  · intro h u v w uv vw uw
    apply h ({u, v, w} : Finset V)
    refine ⟨?_, by simp [card_insert_of_notMem, uv.ne, uw.ne, vw.ne]⟩
    intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | assumption | exact uv.symm | exact vw.symm | exact uw.symm
  · intro h s hs
    obtain ⟨u, v, w, _, _, _, rfl⟩ := Finset.card_eq_three.mp hs.2
    exact h u v w (hs.1 (by simp) (by simp) ‹u ≠ v›)
      (hs.1 (by simp) (by simp) ‹v ≠ w›) (hs.1 (by simp) (by simp) ‹u ≠ w›)

private def PrivateTo {V : Type*} (G : SimpleGraph V) (D : Finset V) (u z : V) : Prop :=
  z ∉ D ∧ G.Adj u z ∧ ∀ t ∈ D, G.Adj t z → t = u

private noncomputable def internalVertices {V : Type*} (G : SimpleGraph V) (D : Finset V) :
    Finset V :=
  open Classical in D.filter fun u => ∃ v ∈ D, G.Adj u v

private theorem card_internalVertices_lt {V : Type*} {G : SimpleGraph V}
    {D R T : Finset V} {u v : V} (hR : R ⊆ D) (hu : u ∈ D) (hv : v ∈ D)
    (huv : G.Adj u v) (hur : u ∉ R)
    (hT : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → x ∈ R) :
    (internalVertices G T).card < (internalVertices G D).card := by
  classical
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hx, y, hy, hxy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hR (hT x hx y hy hxy), y, hR (hT y hy x hx hxy.symm), hxy⟩
  · intro heq
    have hm : u ∈ internalVertices G D := mem_filter.mpr ⟨hu, v, hv, huv⟩
    rw [← heq] at hm
    obtain ⟨hm, y, hy, huy⟩ := mem_filter.mp hm
    exact hur (hT u hm y hy huy)

private theorem privateTo_of_erase {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {D : Finset V} (dom : G.IsDominating D) {u v z : V} (hv : v ∈ D) (huv : G.Adj u v)
    (hz : ¬ (z ∈ D.erase u ∨ ∃ t ∈ D.erase u, G.Adj t z)) : PrivateTo G D u z := by
  have hze : z ≠ u := by
    rintro rfl
    exact hz (.inr ⟨v, mem_erase.mpr ⟨huv.ne.symm, hv⟩, huv.symm⟩)
  have hzd : z ∉ D := fun h => hz (.inl (mem_erase.mpr ⟨hze, h⟩))
  have only (t : V) (ht : t ∈ D) (htz : G.Adj t z) : t = u := by
    by_contra h
    exact hz (.inr ⟨t, mem_erase.mpr ⟨h, ht⟩, htz⟩)
  rcases dom z with h | ⟨t, ht, htz⟩
  · exact (hzd h).elim
  · exact ⟨hzd, only t ht htz ▸ htz, only⟩

-- Minimize the number of non-isolated vertices inside a minimum dominating set. Replacing one
-- end of an internal edge by its sole private neighbor would improve this secondary minimum.
private theorem two_private_neighbors {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Finset V}
    (dom : G.IsDominating D) (hD : D.card = G.dominationNumber)
    (best : ∀ T : Finset V, T.card = D.card → G.IsDominating T →
      (internalVertices G D).card ≤ (internalVertices G T).card)
    {u v : V} (hu : u ∈ D) (hv : v ∈ D) (huv : G.Adj u v) :
    ∃ a a', a ≠ a' ∧ PrivateTo G D u a ∧ PrivateTo G D u a' := by
  classical
  have hcard := card_erase_add_one hu
  have h : ¬ G.IsDominating (D.erase u : Finset V) := by
    intro hd
    have := G.dominationNumber_le_card hd
    omega
  obtain ⟨a, ha⟩ := not_forall.mp h
  have pa := privateTo_of_erase dom hv huv ha
  by_contra! unique
  let T := insert a (D.erase u)
  have hsize : T.card = D.card := by
    rw [card_insert_of_notMem (fun h => pa.1 (erase_subset _ _ h))]
    exact hcard
  have hdom : G.IsDominating T := by
    intro z
    by_cases hz : z ∈ D.erase u ∨ ∃ t ∈ D.erase u, G.Adj t z
    · rcases hz with hz | ⟨t, ht, htz⟩
      · exact .inl (mem_insert_of_mem hz)
      · exact .inr ⟨t, mem_insert_of_mem ht, htz⟩
    · have he : a = z := by
        by_contra hne
        exact unique a z hne pa (privateTo_of_erase dom hv huv hz)
      exact .inl (he ▸ mem_insert_self _ _)
  refine (not_lt_of_ge (best T hsize hdom)) (card_internalVertices_lt
    (erase_subset u D) hu hv huv (notMem_erase u D) ?_)
  intro x hx y hy hxy
  rcases mem_insert.mp hx with rfl | hx
  · rcases mem_insert.mp hy with rfl | hy
    · exact (G.irrefl hxy).elim
    · exact ((mem_erase.mp hy).1 (pa.2.2 y (erase_subset _ _ hy) hxy.symm)).elim
  · exact hx

-- The condition on every two-by-two choice forces each missing cross edge to be the only
-- missing edge in its row and column. Its endpoints can replace the two adjacent dominators.
private theorem choose_cross {V : Type*} {r : V → V → Prop} {A B : V → Prop}
    (hA : ∃ a a', a ≠ a' ∧ A a ∧ A a') (hB : ∃ b b', b ≠ b' ∧ B b ∧ B b')
    (h : ∀ a a' b b', a ≠ a' → b ≠ b' → A a → A a' → B b → B b' →
      CrossChoice r a a' b b') :
    ∃ a b, A a ∧ B b ∧ ¬ r a b ∧ (∀ x, A x → x ≠ a → r x b) ∧
      (∀ y, B y → y ≠ b → r a y) := by
  classical
  obtain ⟨a₀, a₁, ha, ha₀, ha₁⟩ := hA
  obtain ⟨b₀, b₁, hb, hb₀, hb₁⟩ := hB
  have missing : ∃ a b, A a ∧ B b ∧ ¬ r a b := by
    rcases h a₀ a₁ b₀ b₁ ha hb ha₀ ha₁ hb₀ hb₁ with h₀ | h₁ | h₂ | h₃
    · exact ⟨a₀, b₀, ha₀, hb₀, h₀.1⟩
    · exact ⟨a₁, b₀, ha₁, hb₀, h₁.1⟩
    · exact ⟨a₀, b₁, ha₀, hb₁, h₂.1⟩
    · exact ⟨a₁, b₁, ha₁, hb₁, h₃.1⟩
  obtain ⟨a, b, ha, hb, hab⟩ := missing
  have otherA : ∃ x, A x ∧ x ≠ a := by
    by_cases he : a₀ = a
    · exact ⟨a₁, ha₁, fun e => ‹a₀ ≠ a₁› (he.trans e.symm)⟩
    · exact ⟨a₀, ha₀, he⟩
  have otherB : ∃ y, B y ∧ y ≠ b := by
    by_cases he : b₀ = b
    · exact ⟨b₁, hb₁, fun e => ‹b₀ ≠ b₁› (he.trans e.symm)⟩
    · exact ⟨b₀, hb₀, he⟩
  refine ⟨a, b, ha, hb, hab, ?_, ?_⟩
  · intro x hx hxa
    obtain ⟨y, hy, hyb⟩ := otherB
    have good := h a x b y hxa.symm hyb.symm ha hx hb hy
    unfold CrossChoice Cross at good
    tauto
  · intro y hy hyb
    obtain ⟨x, hx, hxa⟩ := otherA
    have good := h a x b y hxa.symm hyb.symm ha hx hb hy
    unfold CrossChoice Cross at good
    tauto

private theorem domination_eq_of_forks {V : Type*} [Fintype V] {G : SimpleGraph V}
    (tri : TriangleFree G.Adj) (fork : ForkCondition G.Adj) :
    G.dominationNumber = G.indepDominationNumber := by
  classical
  let P : ℕ → Prop := fun k => ∃ D : Finset V,
    D.card = G.dominationNumber ∧ G.IsDominating D ∧ (internalVertices G D).card = k
  have ex : ∃ k, P k := by
    obtain ⟨D, hD, dom⟩ := G.exists_dominationNumber_eq_card
    exact ⟨_, D, hD, dom, rfl⟩
  obtain ⟨D, hD, dom, hmin⟩ := Nat.find_spec ex
  have best (T : Finset V) (hs : T.card = D.card) (ht : G.IsDominating T) :
      (internalVertices G D).card ≤ (internalVertices G T).card := by
    rw [hmin]
    exact Nat.find_min' ex ⟨T, hs.trans hD, ht, rfl⟩
  suffices ind : G.IsIndepSet D by
    obtain ⟨S, hs, _, hdom⟩ := G.exists_indepDominationNumber_eq_card
    exact le_antisymm ((G.dominationNumber_le_card hdom).trans_eq hs)
      ((G.indepDominationNumber_le_card ⟨ind, dom⟩).trans_eq hD)
  intro u hu v hv _ huv
  obtain ⟨a, b, pa, pb, hab, coverA, coverB⟩ := choose_cross
    (two_private_neighbors dom hD best hu hv huv)
    (two_private_neighbors dom hD best hv hu huv.symm) (r := G.Adj)
    (by
      intro a a' b b' ha hb pa pa' pb pb'
      exact fork u v a a' b b' ⟨huv, pa.2.1, pa'.2.1, pb.2.1, pb'.2.1,
        ha, hb, fun e => pa.1 (e ▸ hv), fun e => pa'.1 (e ▸ hv),
        fun e => pb.1 (e ▸ hu), fun e => pb'.1 (e ▸ hu)⟩)
  let R := (D.erase u).erase v
  let T := insert a (insert b R)
  have subR : R ⊆ D := (erase_subset _ _).trans (erase_subset _ _)
  have hr (x : V) : x ∈ R ↔ x ≠ u ∧ x ≠ v ∧ x ∈ D := by
    simp only [R, mem_erase]
    tauto
  have ne : a ≠ b := by
    rintro rfl
    exact tri u v a huv pb.2.1 pa.2.1
  have huR : u ∉ R := fun h => (hr u).mp h |>.1 rfl
  have hbR : b ∉ R := fun h => pb.1 (subR h)
  have haR : a ∉ insert b R := fun h => (mem_insert.mp h).elim ne (fun h => pa.1 (subR h))
  have hsize : T.card = D.card := by
    have hv' : v ∈ D.erase u := mem_erase.mpr ⟨huv.ne.symm, hv⟩
    have e₁ := card_erase_add_one hu
    have e₂ := card_erase_add_one hv'
    rw [card_insert_of_notMem haR, card_insert_of_notMem hbR]
    change R.card + 1 + 1 = D.card
    change R.card + 1 = (D.erase u).card at e₂
    omega
  have hdom : G.IsDominating T := by
    intro z
    have haT : a ∈ T := mem_insert_self _ _
    have hbT : b ∈ T := mem_insert_of_mem (mem_insert_self _ _)
    have subT : R ⊆ T := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
    by_cases zu : z = u
    · exact .inr ⟨a, haT, zu.symm ▸ pa.2.1.symm⟩
    by_cases zv : z = v
    · exact .inr ⟨b, hbT, zv.symm ▸ pb.2.1.symm⟩
    by_cases hz : z ∈ R ∨ ∃ x ∈ R, G.Adj x z
    · rcases hz with hz | ⟨x, hx, hxz⟩
      · exact .inl (subT hz)
      · exact .inr ⟨x, subT hx, hxz⟩
    have nz : z ∉ D := fun h => hz (.inl ((hr z).mpr ⟨zu, zv, h⟩))
    obtain hd | ⟨x, hx, hxz⟩ := dom z
    · exact (nz hd).elim
    have ends (x : V) (hx : x ∈ D) (hxz : G.Adj x z) : x = u ∨ x = v := by
      by_contra! h
      exact hz (.inr ⟨x, (hr x).mpr ⟨h.1, h.2, hx⟩, hxz⟩)
    rcases ends x hx hxz with ex | ex <;> subst x
    · have p : PrivateTo G D u z := ⟨nz, hxz, fun t ht htz =>
        (ends t ht htz).resolve_right (fun e => tri u v z huv (e ▸ htz) hxz)⟩
      by_cases e : z = a
      · exact .inl (e.symm ▸ haT)
      · exact .inr ⟨b, hbT, (coverA z p e).symm⟩
    · have p : PrivateTo G D v z := ⟨nz, hxz, fun t ht htz =>
        (ends t ht htz).resolve_left (fun e => tri v u z huv.symm (e ▸ htz) hxz)⟩
      by_cases e : z = b
      · exact .inl (e.symm ▸ hbT)
      · exact .inr ⟨a, haT, coverB z p e⟩
  refine (not_lt_of_ge (best T hsize hdom))
    (card_internalVertices_lt subR hu hv huv huR ?_)
  have clearA (z : V) (hz : z ∈ R) : ¬ G.Adj a z :=
    fun h => (hr z).mp hz |>.1 (pa.2.2 z (subR hz) h.symm)
  have clearB (z : V) (hz : z ∈ R) : ¬ G.Adj b z :=
    fun h => (hr z).mp hz |>.2.1 (pb.2.2 z (subR hz) h.symm)
  intro x hx y hy hxy
  simp only [T, mem_insert] at hx hy
  rcases hx with rfl | rfl | hx
  · rcases hy with rfl | rfl | hy
    · exact (G.irrefl hxy).elim
    · exact (hab hxy).elim
    · exact (clearA _ hy hxy).elim
  · rcases hy with rfl | rfl | hy
    · exact (hab hxy.symm).elim
    · exact (G.irrefl hxy).elim
    · exact (clearB _ hy hxy).elim
  · exact hx

-- Conversely, the central edge dominates the six vertices. An independent dominating pair
-- must choose one outer vertex on each side and cover both unchosen outer vertices.
private theorem crossChoice_of_small {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (tri : TriangleFree G.Adj) {u v a a' b b' : V} (fork : Forks G.Adj u v a a' b b')
    {S : Finset V} (small : S.card ≤ 2)
    (sub : S ⊆ {u, v, a, a', b, b'}) (ind : G.IsIndepSet S)
    (dom : ∀ z ∈ ({u, v, a, a', b, b'} : Finset V), z ∈ S ∨ ∃ t ∈ S, G.Adj t z) :
    CrossChoice G.Adj a a' b b' := by
  obtain ⟨uv, ua, ua', vb, vb', aa', bb', av, a'v, bu, b'u⟩ := fork
  have ub : ¬ G.Adj u b := tri _ _ _ uv vb
  have ub' : ¬ G.Adj u b' := tri _ _ _ uv vb'
  have va : ¬ G.Adj v a := tri _ _ _ uv.symm ua
  have va' : ¬ G.Adj v a' := tri _ _ _ uv.symm ua'
  have naa' : ¬ G.Adj a a' := tri _ _ _ ua.symm ua'
  have nbb' : ¬ G.Adj b b' := tri _ _ _ vb.symm vb'
  have apart (x y : V) (hx : x ∈ S) (hy : y ∈ S) : ¬ G.Adj x y :=
    fun h => ind hx hy h.ne h
  have inside (z : V) (hz : z ∈ S) : z = u ∨ z = v ∨ z = a ∨ z = a' ∨ z = b ∨ z = b' := by
    simpa only [mem_insert, mem_singleton] using sub hz
  have covered (z : V) (hz : z = u ∨ z = v ∨ z = a ∨ z = a' ∨ z = b ∨ z = b') :
      z ∈ S ∨ ∃ t ∈ S, G.Adj t z := dom z (by simpa only [mem_insert, mem_singleton] using hz)
  have cannotThree {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : False := by
    have hle := card_le_card (show ({x, y, z} : Finset V) ⊆ S by
      simp [insert_subset_iff, hx, hy, hz])
    rw [show ({x, y, z} : Finset V).card = 3 from
      card_eq_three.mpr ⟨x, y, z, xy, xz, yz, rfl⟩] at hle
    omega
  have nu : u ∉ S := by
    intro hu
    have only (t : V) (ht : t ∈ S) : t = u ∨ t = b ∨ t = b' := by
      rcases inside t ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact (apart u _ hu ht uv).elim
      · exact (apart u _ hu ht ua).elim
      · exact (apart u _ hu ht ua').elim
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    have hb : b ∈ S := by
      rcases covered b (by simp) with h | ⟨t, ht, h⟩
      · exact h
      rcases only t ht with rfl | rfl | rfl
      · exact (ub h).elim
      · exact ht
      · exact (nbb' h.symm).elim
    have hb' : b' ∈ S := by
      rcases covered b' (by simp) with h | ⟨t, ht, h⟩
      · exact h
      rcases only t ht with rfl | rfl | rfl
      · exact (ub' h).elim
      · exact (nbb' h).elim
      · exact ht
    exact cannotThree hu hb hb' bu.symm b'u.symm bb'
  have nv : v ∉ S := by
    intro hv
    have only (t : V) (ht : t ∈ S) : t = v ∨ t = a ∨ t = a' := by
      rcases inside t ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (nu ht).elim
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · exact (apart v _ hv ht vb).elim
      · exact (apart v _ hv ht vb').elim
    have ha : a ∈ S := by
      rcases covered a (by simp) with h | ⟨t, ht, h⟩
      · exact h
      rcases only t ht with rfl | rfl | rfl
      · exact (va h).elim
      · exact ht
      · exact (naa' h.symm).elim
    have ha' : a' ∈ S := by
      rcases covered a' (by simp) with h | ⟨t, ht, h⟩
      · exact h
      rcases only t ht with rfl | rfl | rfl
      · exact (va' h).elim
      · exact (naa' h).elim
      · exact ht
    exact cannotThree hv ha ha' av.symm a'v.symm aa'
  have chooseA : a ∈ S ∨ a' ∈ S := by
    rcases covered u (by simp) with hu | ⟨t, ht, htu⟩
    · exact (nu hu).elim
    rcases inside t ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (nu ht).elim
    · exact (nv ht).elim
    · exact .inl ht
    · exact .inr ht
    · exact (ub htu.symm).elim
    · exact (ub' htu.symm).elim
  have chooseB : b ∈ S ∨ b' ∈ S := by
    rcases covered v (by simp) with hv | ⟨t, ht, htv⟩
    · exact (nv hv).elim
    rcases inside t ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (nu ht).elim
    · exact (nv ht).elim
    · exact (va htv.symm).elim
    · exact (va' htv.symm).elim
    · exact .inl ht
    · exact .inr ht
  have crossing {x x' y y' : V} (hx : x ∈ S) (hy : y ∈ S)
      (ux : G.Adj u x) (ux' : G.Adj u x') (vy : G.Adj v y) (vy' : G.Adj v y')
      (xx' : x ≠ x') (yy' : y ≠ y')
      (dx : x' ∈ S ∨ ∃ t ∈ S, G.Adj t x')
      (dy : y' ∈ S ∨ ∃ t ∈ S, G.Adj t y') : Cross G.Adj x x' y y' := by
    have disjointSides {p q : V} (up : G.Adj u p) (vq : G.Adj v q) : p ≠ q :=
      fun e => tri u v q uv vq (e ▸ up)
    have eq : ({x, y} : Finset V) = S :=
      eq_of_subset_of_card_le (by simp [insert_subset_iff, hx, hy])
        (by simpa [card_insert_of_notMem, disjointSides ux vy] using small)
    have h₁ : G.Adj y x' := by
      rw [← eq] at dx
      rcases dx with h | ⟨t, ht, h⟩
      · simp only [mem_insert, mem_singleton] at h
        exact (h.elim xx'.symm (disjointSides ux' vy)).elim
      · rcases mem_insert.mp ht with rfl | ht
        · exact (tri _ u x' ux.symm ux' h).elim
        · rw [mem_singleton.mp ht] at h
          exact h
    have h₂ : G.Adj x y' := by
      rw [← eq] at dy
      rcases dy with h | ⟨t, ht, h⟩
      · simp only [mem_insert, mem_singleton] at h
        exact (h.elim (disjointSides ux vy').symm yy'.symm).elim
      · rcases mem_insert.mp ht with rfl | ht
        · exact h
        · rw [mem_singleton.mp ht] at h
          exact (tri y v y' vy.symm vy' h).elim
    exact ⟨apart x y hx hy, h₂, h₁.symm⟩
  rcases chooseA with ha | ha <;> rcases chooseB with hb | hb
  · exact .inl (crossing ha hb ua ua' vb vb' aa' bb' (covered a' (by simp)) (covered b' (by simp)))
  · exact .inr (.inr (.inl (crossing ha hb ua ua' vb' vb aa' bb'.symm
      (covered a' (by simp)) (covered b (by simp)))))
  · exact .inr (.inl (crossing ha hb ua' ua vb vb' aa'.symm bb'
      (covered a (by simp)) (covered b' (by simp))))
  · exact .inr (.inr (.inr (crossing ha hb ua' ua vb' vb aa'.symm bb'.symm
      (covered a (by simp)) (covered b (by simp)))))

private theorem dominationPerfect_iff_forks {n : ℕ} {G : SimpleGraph (Fin n)}
    (tri : TriangleFree G.Adj) : IsDominationPerfect G ↔ ForkCondition G.Adj := by
  classical
  constructor
  · intro perf u v a a' b b' fork
    let U : Finset (Fin n) := {u, v, a, a', b, b'}
    let H := G.induce (U : Set (Fin n))
    let uc : (U : Set (Fin n)) := ⟨u, by simp [U]⟩
    let vc : (U : Set (Fin n)) := ⟨v, by simp [U]⟩
    have dominates : H.IsDominating ({uc, vc} : Finset (U : Set (Fin n))) := by
      intro z
      have hz := z.property
      change z.val ∈ U at hz
      simp only [U, mem_insert, mem_singleton] at hz
      rcases hz with hz | hz | hz | hz | hz | hz
      · exact .inl (by simp [show z = uc from Subtype.ext hz])
      · exact .inl (by simp [show z = vc from Subtype.ext hz])
      · exact .inr ⟨uc, by simp, by change G.Adj u z.val; rw [hz]; exact fork.2.1⟩
      · exact .inr ⟨uc, by simp, by change G.Adj u z.val; rw [hz]; exact fork.2.2.1⟩
      · exact .inr ⟨vc, by simp, by change G.Adj v z.val; rw [hz]; exact fork.2.2.2.1⟩
      · exact .inr ⟨vc, by simp, by change G.Adj v z.val; rw [hz]; exact fork.2.2.2.2.1⟩
    have cap := H.dominationNumber_le_card dominates
    have hcard : ({uc, vc} : Finset (U : Set (Fin n))).card = 2 :=
      card_eq_two.mpr ⟨uc, vc, fun h =>
        (SimpleGraph.Adj.ne (G := G) fork.1) (congrArg Subtype.val h), rfl⟩
    obtain ⟨D, dcard, ind, dom⟩ := H.exists_indepDominationNumber_eq_card
    let emb : (U : Set (Fin n)) ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    have size : (D.map emb).card ≤ 2 := by
      rw [card_map, dcard, ← perf U]
      exact cap.trans_eq hcard
    refine crossChoice_of_small tri fork size ?_ ?_ ?_
    · intro z hz
      obtain ⟨t, _, rfl⟩ := mem_map.mp hz
      exact t.property
    · intro x hx y hy hne hxy
      obtain ⟨s, hs, rfl⟩ := mem_map.mp hx
      obtain ⟨t, ht, rfl⟩ := mem_map.mp hy
      exact ind hs ht (fun e => hne (congrArg emb e)) hxy
    · intro z hz
      let t : (U : Set (Fin n)) := ⟨z, hz⟩
      rcases dom t with ht | ⟨y, hy, hyt⟩
      · exact .inl (mem_map.mpr ⟨t, ht, rfl⟩)
      · exact .inr ⟨emb y, mem_map_of_mem _ hy, hyt⟩
  · intro fork U
    apply domination_eq_of_forks
    · exact fun u v w => tri u.val v.val w.val
    · intro u v a a' b b' h
      obtain ⟨uv, ua, ua', vb, vb', aa', bb', av, a'v, bu, b'u⟩ := h
      exact fork u.val v.val a.val a'.val b.val b'.val ⟨uv, ua, ua', vb, vb',
        fun e => aa' (Subtype.ext e), fun e => bb' (Subtype.ext e),
        fun e => av (Subtype.ext e), fun e => a'v (Subtype.ext e),
        fun e => bu (Subtype.ext e), fun e => b'u (Subtype.ext e)⟩

open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)


private theorem polyId : IsPolyTime (id : (List Bool) → (List Bool)) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private structure Read {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) where
  run : (List Bool) → (List Bool)
  poly : IsPolyTime run
  correct : ∀ {x a}, bitDecode x = some a → bitDecode (run x) = some (f a)

private structure Check {α : Type} [BitstringEncoding α] (p : α → Prop) where
  run : (List Bool) → Bool
  poly : IsPolyTime run
  correct : ∀ {x a}, bitDecode x = some a → (run x = true ↔ p a)

private def Read.input {α : Type} [BitstringEncoding α] : Read (id : α → α) :=
  ⟨id, polyId, id⟩

private def Read.fst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (r : Read f) : Read (fun a => (f a).1) :=
  ⟨_, r.poly.comp polyFirstFrame, fun h => (decode_pair_fields (r.correct h)).1⟩

private def Read.snd {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (r : Read f) : Read (fun a => (f a).2) :=
  ⟨_, r.poly.comp polyAfterFrame, fun h => (decode_pair_fields (r.correct h)).2⟩

private def Read.const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (b : β) :
    Read (fun _ : α => b) :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode b⟩

private def Read.add {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (r : Read f) (s : Read g) : Read (fun a => f a + g a) where
  run := fun x => encodeNat (decodeNat (r.run x) + decodeNat (s.run x))
  poly := polyEncodeAdd r.poly s.poly
  correct h := by
    rw [show decodeNat (r.run _) = f _ from Option.some.inj (r.correct h),
      show decodeNat (s.run _) = g _ from Option.some.inj (s.correct h)]
    exact bitDecode_bitEncode _

private def Check.and {α : Type} [BitstringEncoding α] {p q : α → Prop}
    (c : Check p) (d : Check q) : Check (fun a => p a ∧ q a) :=
  ⟨fun x => c.run x && d.run x, combine Bool.and c.poly d.poly,
    fun h => by rw [Bool.and_eq_true, c.correct h, d.correct h]⟩

private def Check.or {α : Type} [BitstringEncoding α] {p q : α → Prop}
    (c : Check p) (d : Check q) : Check (fun a => p a ∨ q a) :=
  ⟨fun x => c.run x || d.run x, combine Bool.or c.poly d.poly,
    fun h => by rw [Bool.or_eq_true, c.correct h, d.correct h]⟩

private def Check.not {α : Type} [BitstringEncoding α] {p : α → Prop}
    (c : Check p) : Check (fun a => ¬ p a) :=
  ⟨fun x => !c.run x, polyNotB c.poly, fun h => by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, c.correct h]⟩

private def Check.imp {α : Type} [BitstringEncoding α] {p q : α → Prop}
    (c : Check p) (d : Check q) : Check (fun a => p a → q a) where
  run := (c.not.or d).run
  poly := (c.not.or d).poly
  correct h := (c.not.or d).correct h |>.trans (by classical tauto)

private def Check.eq {α : Type} [BitstringEncoding α] {f g : α → ℕ} (r : Read f) (s : Read g) :
    Check (fun a => f a = g a) where
  run := fun x => decide (decodeNat (r.run x) = decodeNat (s.run x))
  poly := polyNatEq r.poly s.poly
  correct h := by
    rw [decide_eq_true_eq, Option.some.inj (r.correct h), Option.some.inj (s.correct h)]

private def Check.lt {α : Type} [BitstringEncoding α] {f g : α → ℕ} (r : Read f) (s : Read g) :
    Check (fun a => f a < g a) where
  run := fun x => decide (decodeNat (r.run x) < decodeNat (s.run x))
  poly := polyNatLt r.poly s.poly
  correct h := by
    rw [decide_eq_true_eq, Option.some.inj (r.correct h), Option.some.inj (s.correct h)]

private theorem decode_pack {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x y : (List Bool)} {a : α} {b : β} (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  simp [bitDecode_prod_eq, hx, hy]

private def Check.all {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {p : α × β → Prop} (r : Read f) (c : Check p) :
    Check (fun a => ∀ b ∈ f a, p (a, b)) where
  run := fun x => allF (fun x y => c.run (delimit x ++ y)) x (r.run x)
  poly := polyAllF ((polyPack polyFirstFrame polyAfterFrame).comp c.poly) polyId r.poly
  correct := by
    classical
    intro x a hx
    rw [allF_decode (r.correct hx) (Q := fun b => decide (p (a, b))) (fun b y hy => by
      exact Bool.eq_iff_iff.mpr ((c.correct (decode_pack hx hy)).trans (by simp)))]
    simp

private def Check.any {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {p : α × β → Prop} (r : Read f) (c : Check p) :
    Check (fun a => ∃ b ∈ f a, p (a, b)) where
  run := fun x => anyF (fun x y => c.run (delimit x ++ y)) x (r.run x)
  poly := polyAnyF ((polyPack polyFirstFrame polyAfterFrame).comp c.poly) polyId r.poly
  correct := by
    classical
    intro x a hx
    rw [anyF_decode (r.correct hx) (Q := fun b => decide (p (a, b))) (fun b y hy => by
      exact Bool.eq_iff_iff.mpr ((c.correct (decode_pack hx hy)).trans (by simp)))]
    simp

private def Check.count {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {g : α → ℕ} (r : Read f) (n : Read g) :
    Check (fun a => (f a).length = g a) where
  run := fun x => frameCountEq (n.run x) (r.run x)
  poly := polyFrameCountEq n.poly r.poly
  correct h := by
    rw [frameCountEq_decode (r.correct h), decide_eq_true_eq, Option.some.inj (n.correct h)]

private def rawEq (x y : (List Bool)) : Bool :=
  countCheck true (delimit x ++ delimit y) [true, true]

private theorem rawEq_correct (x y : (List Bool)) : rawEq x y = true ↔ x = y := by
  have h := undelimitBlocks_flatten_delimit [x, y]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at h
  simp only [rawEq, countCheck, h]
  by_cases he : x = y <;> simp [he, Ne.symm, List.count_cons, beq_iff_eq]

private theorem polyRawEq :
    IsPolyTime fun x => rawEq (firstFrame x) (afterFrame x) :=
  (StreamScan.polyPair (polyPack polyFirstFrame (polyAfterFrame.comp StreamScan.polyDelimit))
    (polyConst [true, true])).comp (isPolyTime_countCheck true)

-- Repeated raw frames are detected by counting. Different frames can decode to the same value,
-- so also test injectivity of decoding on the frames that occur.
private def Check.nodup {α β : Type} [BitstringEncoding α] [BitstringEncoding β] [Inhabited β]
    {f : α → List β} (r : Read f) (eq : Check (fun p : β × β => p.1 = p.2)) :
    Check (fun a => (f a).Nodup) := by
  let distinct : (List Bool) → (List Bool) → Bool := fun x y => !(eq.run (delimit x ++ y)) || rawEq x y
  have pd : IsPolyTime fun s => distinct (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB ((polyPack polyFirstFrame polyAfterFrame).comp eq.poly)) polyRawEq
  refine ⟨fun x => countCheck false (r.run x) [true, true] &&
      allF (fun s b => allF distinct b s) (r.run x) (r.run x),
    combine Bool.and
      ((StreamScan.polyPair r.poly (polyConst [true, true])).comp (isPolyTime_countCheck false))
      (polyAllF (P := fun s b => allF distinct b s)
        (polyAllF (P := distinct) pd polyAfterFrame polyFirstFrame) r.poly r.poly), ?_⟩
  intro x a hx
  have h := r.correct hx
  change (undelimitBlocks (r.run x)).bind (List.mapM bitDecode) = some (f a) at h
  obtain ⟨bs, hbs, hd⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hd
  have hpair {s t : (List Bool)} {b c : β} (hs : bitDecode s = some b) (ht : bitDecode t = some c) :
      distinct s t = true ↔ (b = c → s = t) := by
    simp [distinct, eq.correct (decode_pack hs ht), rawEq_correct, or_iff_not_imp_left]
  simp only [countCheck, allF, hbs, Bool.and_eq_true, List.all_eq_true, beq_false,
    Bool.not_eq_true', decide_eq_false_iff_not, List.length_cons, List.length_nil]
  have nd : (∀ s ∈ bs, ¬ 2 ≤ bs.count s) ↔ bs.Nodup := by
    rw [List.nodup_iff_count_le_one]
    constructor
    · intro h s
      by_cases hs : s ∈ bs
      · have := h s hs
        omega
      · simp [List.count_eq_zero_of_not_mem hs]
    · exact fun h s _ => by have := h s; omega
  rw [nd]
  let value (s : (List Bool)) := (bitDecode (α := β) s).getD default
  have decoded {ss : List (List Bool)} {ys : List β}
      (h : List.Forall₂ (fun w y => bitDecode w = some y) ss ys) :
      ss.map value = ys ∧ ∀ s ∈ ss, bitDecode s = some (value s) := by
    induction h with
    | nil => simp
    | cons h _ ih =>
      refine ⟨by simp [value, h, ih.1], ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | ht
      · simp [value, h]
      · exact ih.2 _ ht
  obtain ⟨hm, good⟩ := decoded hf
  rw [← hm]
  constructor
  · rintro ⟨hnd, sep⟩
    exact (List.nodup_map_iff_inj_on hnd).mpr fun x hx y hy he =>
      (hpair (good x hx) (good y hy)).mp (sep x hx y hy) he
  · intro hnd
    refine ⟨List.Nodup.of_map _ hnd, fun x hx y hy => ?_⟩
    exact (hpair (good x hx) (good y hy)).mpr (List.inj_on_of_nodup_map hnd hx hy)



private def related (es : (List (ℕ × ℕ))) (a b : ℕ) : Prop :=
  a ≠ b ∧ ((a, b) ∈ es ∨ (b, a) ∈ es)

private def LocalTriangles (es : (List (ℕ × ℕ))) (vs : List ℕ) : Prop :=
  ∀ u ∈ vs, ∀ v ∈ vs, ∀ w ∈ vs,
    related es u v → related es v w → ¬ related es u w

private def LocalForks (es : (List (ℕ × ℕ))) (vs : List ℕ) : Prop :=
  ∀ u ∈ vs, ∀ v ∈ vs, ∀ a ∈ vs, ∀ c ∈ vs, ∀ b ∈ vs, ∀ d ∈ vs,
    Forks (related es) u v a c b d → CrossChoice (related es) a c b d

private theorem edge_iff (i : DominatingSetInstance) (a b : Fin i.1) :
    (Graph i).Adj a b ↔ related i.2.1 a.val b.val := by
  change (a ≠ b ∧ _) ↔ (a.val ≠ b.val ∧ _)
  simp only [Fin.val_ne_iff]

private theorem fork_iff (i : DominatingSetInstance) (u v a c b d : Fin i.1) :
    Forks (Graph i).Adj u v a c b d ↔
      Forks (related i.2.1) u.val v.val a.val c.val b.val d.val := by
  simp only [Forks, edge_iff, Fin.val_ne_iff]

private theorem cross_iff (i : DominatingSetInstance) (a c b d : Fin i.1) :
    CrossChoice (Graph i).Adj a c b d ↔
      CrossChoice (related i.2.1) a.val c.val b.val d.val := by
  simp only [CrossChoice, Cross, edge_iff]

private theorem local_criteria (i : DominatingSetInstance) (vs : List ℕ)
    (bounds : ∀ v ∈ vs, v < i.1)
    (covers : ∀ e ∈ i.2.1, e.1 ∈ vs ∧ e.2 ∈ vs) :
    (LocalTriangles i.2.1 vs ∧ LocalForks i.2.1 vs) ↔
      (Graph i).CliqueFree 3 ∧ IsDominationPerfect (Graph i) := by
  have ends {u v : Fin i.1} (h : (Graph i).Adj u v) : u.val ∈ vs ∧ v.val ∈ vs := by
    rcases h.2 with he | he
    · exact covers _ he
    · exact (covers _ he).symm
  rw [cliqueFree_iff_triangleFree]
  constructor
  · rintro ⟨t, f⟩
    have tri : TriangleFree (Graph i).Adj := fun u v w uv vw uw =>
      t _ (ends uv).1 _ (ends uv).2 _ (ends vw).2
        ((edge_iff ..).mp uv) ((edge_iff ..).mp vw) ((edge_iff ..).mp uw)
    refine ⟨tri, (dominationPerfect_iff_forks tri).mpr ?_⟩
    intro u v a c b d h
    exact (cross_iff ..).mpr (f _ (ends h.1).1 _ (ends h.1).2 _ (ends h.2.1).2
      _ (ends h.2.2.1).2 _ (ends h.2.2.2.1).2 _ (ends h.2.2.2.2.1).2 ((fork_iff ..).mp h))
  · rintro ⟨tri, perf⟩
    let vtx (v : ℕ) (hv : v ∈ vs) : Fin i.1 := ⟨v, bounds v hv⟩
    constructor
    · intro u hu v hv w hw uv vw uw
      exact tri (vtx u hu) (vtx v hv) (vtx w hw) ((edge_iff ..).mpr uv)
        ((edge_iff ..).mpr vw) ((edge_iff ..).mpr uw)
    · intro u hu v hv a ha c hc b hb d hd h
      exact (cross_iff i (vtx a ha) (vtx c hc) (vtx b hb) (vtx d hd)).mp
        ((dominationPerfect_iff_forks tri).mp perf (vtx u hu) (vtx v hv) _ _ _ _
          ((fork_iff ..).mpr h))

section Checks

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Read.outer {f : α → β} (r : Read f) : Read (fun p : α × γ => f p.1) :=
  ⟨_, polyFirstFrame.comp r.poly, fun h => r.correct (decode_pair_fields h).1⟩

private def lastField : Read (Prod.snd : α × β → β) := Read.input.snd

private def Check.iff {p q : α → Prop} (c : Check p) (h : ∀ a, p a ↔ q a) : Check q :=
  ⟨c.run, c.poly, fun hx => (c.correct hx).trans (h _)⟩

private def Check.mem {f : α → List ℕ} {g : α → ℕ} (r : Read f) (v : Read g) :
    Check (fun a => g a ∈ f a) :=
  (Check.any r (Check.eq lastField v.outer)).iff (fun _ => by simp)

private def edgeMember {es : α → (List (ℕ × ℕ))} {a b : α → ℕ} (e : Read es) (x : Read a) (y : Read b) :
    Check (fun z => (a z, b z) ∈ es z) :=
  (Check.any e ((Check.eq lastField.fst x.outer).and (Check.eq lastField.snd y.outer))).iff
    (fun z => by
      constructor
      · rintro ⟨⟨i, j⟩, h, hi, hj⟩
        exact (Prod.ext hi hj : (i, j) = (a z, b z)) ▸ h
      · intro h
        exact ⟨_, h, rfl, rfl⟩)

private def checkAdj {es : α → (List (ℕ × ℕ))} {a b : α → ℕ} (e : Read es) (x : Read a) (y : Read b) :
    Check (fun z => related (es z) (a z) (b z)) :=
  (Check.eq x y).not.and ((edgeMember e x y).or (edgeMember e y x))

private def checkTriangles {es : α → (List (ℕ × ℕ))} {vs : α → List ℕ} (e : Read es) (l : Read vs) :
    Check (fun z => LocalTriangles (es z) (vs z)) :=
  .all l (.all l.outer (.all l.outer.outer
    (let edges := e.outer.outer.outer
     let u := lastField.outer.outer
     let v := lastField.outer
     let w := lastField
     (checkAdj edges u v).imp ((checkAdj edges v w).imp (checkAdj edges u w).not))))

private def checkCross {es : α → (List (ℕ × ℕ))} {a c b d : α → ℕ} (e : Read es)
    (x : Read a) (y : Read c) (z : Read b) (t : Read d) :
    Check (fun i => Cross (related (es i)) (a i) (c i) (b i) (d i)) :=
  (checkAdj e x z).not.and ((checkAdj e x t).and (checkAdj e y z))

private def checkForkAt {es : α → (List (ℕ × ℕ))} {u v a c b d : α → ℕ} (e : Read es)
    (p : Read u) (q : Read v) (x : Read a) (y : Read c) (z : Read b) (t : Read d) :
    Check (fun i => Forks (related (es i)) (u i) (v i) (a i) (c i) (b i) (d i) →
      CrossChoice (related (es i)) (a i) (c i) (b i) (d i)) := by
  apply Check.imp
  · exact (checkAdj e p q).and <| (checkAdj e p x).and <| (checkAdj e p y).and <|
      (checkAdj e q z).and <| (checkAdj e q t).and <| (Check.eq x y).not.and <|
      (Check.eq z t).not.and <| (Check.eq x q).not.and <| (Check.eq y q).not.and <|
      (Check.eq z p).not.and (Check.eq t p).not
  · exact (checkCross e x y z t).or <| (checkCross e y x z t).or <|
      (checkCross e x y t z).or (checkCross e y x t z)

private def checkForks {es : α → (List (ℕ × ℕ))} {vs : α → List ℕ} (e : Read es) (l : Read vs) :
    Check (fun z => LocalForks (es z) (vs z)) :=
  .all l (.all l.outer (.all l.outer.outer (.all l.outer.outer.outer
    (.all l.outer.outer.outer.outer (.all l.outer.outer.outer.outer.outer
      (checkForkAt e.outer.outer.outer.outer.outer.outer lastField.outer.outer.outer.outer.outer
        lastField.outer.outer.outer.outer lastField.outer.outer.outer lastField.outer.outer
        lastField.outer lastField))))))

end Checks

private abbrev Certificate := List ℕ × ℕ × List ℕ

private def Accepts (i : DominatingSetInstance) (c : Certificate) : Prop :=
  let (vs, m, omitted) := c
  DominatingSet.WellFormed i ∧ 0 < i.2.2 ∧ ¬ i.1 < i.2.2 ∧
    (∀ v ∈ vs, v < i.1) ∧ (∀ e ∈ i.2.1, e.1 ∈ vs ∧ e.2 ∈ vs) ∧
    LocalTriangles i.2.1 vs ∧ LocalForks i.2.1 vs ∧
    omitted.Nodup ∧ omitted.length = m ∧ ¬ i.2.2 + m < i.1 ∧
    ∀ v ∈ omitted, v < i.1 ∧ ∃ u ∈ vs, u ∉ omitted ∧ related i.2.1 u v

private def checkGraph {α : Type} [BitstringEncoding α] {f : α → DominatingSetInstance}
    (r : Read f) : Check (fun z => DominatingSet.WellFormed (f z)) := by
  let es := r.snd.fst
  let n := r.fst
  let eqPair := ((Check.eq (Read.input (α := (ℕ × ℕ) × (ℕ × ℕ))).fst.fst
    Read.input.snd.fst).and (Check.eq Read.input.fst.snd Read.input.snd.snd)).iff
      (fun _ => Prod.ext_iff.symm)
  exact (Check.nodup es eqPair).and <| Check.all es <|
    (Check.lt lastField.fst n.outer).and <| (Check.lt lastField.snd n.outer).and <|
    (Check.eq lastField.fst lastField.snd).not.and
      (edgeMember es.outer lastField.snd lastField.fst).not

private def checkCert : Check (fun z : DominatingSetInstance × Certificate => Accepts z.1 z.2) := by
  let r : Read (id : DominatingSetInstance × Certificate → _) := Read.input
  let es := r.fst.snd.fst
  let n := r.fst.fst
  let k := r.fst.snd.snd
  let vs := r.snd.fst
  let m := r.snd.snd.fst
  let omitted := r.snd.snd.snd
  exact (checkGraph r.fst).and <| (Check.lt (Read.const 0) k).and <| (Check.lt n k).not.and <|
    (Check.all vs (Check.lt lastField n.outer)).and <|
    (Check.all es ((Check.mem vs.outer lastField.fst).and
      (Check.mem vs.outer lastField.snd))).and <|
    (checkTriangles es vs).and <| (checkForks es vs).and <|
    (Check.nodup omitted (Check.eq Read.input.fst Read.input.snd)).and <|
    (Check.count omitted m).and <| (Check.lt (k.add m) n).not.and <|
    Check.all omitted ((Check.lt lastField n.outer).and
      (Check.any vs.outer ((Check.mem omitted.outer.outer lastField).not.and
        (checkAdj es.outer.outer lastField lastField.outer))))


private theorem accepts_sound {i : DominatingSetInstance} {c : Certificate} (h : Accepts i c) :
    WellFormed i ∧ DominatingSetFeasible i := by
  classical
  obtain ⟨vs, m, omitted⟩ := c
  obtain ⟨base, pos, cap, bounds, covers, tri, fork, nd, len, budget, reached⟩ := h
  obtain ⟨tf, perfect⟩ := (local_criteria i vs bounds covers).mp ⟨tri, fork⟩
  let off := univ.filter fun v : Fin i.1 => v.val ∈ omitted
  have mem_off (v : Fin i.1) : v ∈ off ↔ v.val ∈ omitted := by simp [off]
  have image_off : off.image Fin.val = omitted.toFinset := by
    ext v
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      exact List.mem_toFinset.mpr ((mem_off u).mp hu)
    · intro hv
      have hm := List.mem_toFinset.mp hv
      let u : Fin i.1 := ⟨v, (reached v hm).1⟩
      exact mem_image.mpr ⟨u, (mem_off u).mpr hm, rfl⟩
  have size := congrArg Finset.card image_off
  rw [card_image_of_injective _ Fin.val_injective, List.toFinset_card_of_nodup nd, len] at size
  refine ⟨⟨base, pos, Nat.le_of_not_gt cap, tf, perfect⟩, offᶜ, ?_, ?_⟩
  · rw [card_compl, Fintype.card_fin, size]
    omega
  · intro v
    by_cases hv : v ∈ off
    · obtain ⟨u, hu, hout, huv⟩ := (reached v.val ((mem_off v).mp hv)).2
      let t : Fin i.1 := ⟨u, bounds u hu⟩
      exact .inr ⟨t, mem_compl.mpr fun h => hout ((mem_off t).mp h), (edge_iff i t v).mpr huv⟩
    · exact .inl (mem_compl.mpr hv)

private def endpoints (es : (List (ℕ × ℕ))) := es.map Prod.fst ++ es.map Prod.snd

private theorem ends_mem {es : (List (ℕ × ℕ))} {e : ℕ × ℕ} (he : e ∈ es) :
    e.1 ∈ endpoints es ∧ e.2 ∈ endpoints es :=
  ⟨List.mem_append_left _ (List.mem_map_of_mem he),
    List.mem_append_right _ (List.mem_map_of_mem he)⟩

private noncomputable def omittedBy {n : ℕ} (s : Finset (Fin n)) := (sᶜ.image Fin.val).toList

private theorem mem_omittedBy {n : ℕ} (s : Finset (Fin n)) (v : Fin n) :
    v.val ∈ omittedBy s ↔ v ∉ s := by
  constructor
  · intro h
    obtain ⟨t, ht, eq⟩ := mem_image.mp (mem_toList.mp h)
    exact Fin.val_injective eq ▸ mem_compl.mp ht
  · intro h
    exact mem_toList.mpr (mem_image.mpr ⟨v, mem_compl.mpr h, rfl⟩)

private noncomputable def certificate (i : DominatingSetInstance) (s : Finset (Fin i.1)) :
    Certificate :=
  (endpoints i.2.1, (omittedBy s).length, omittedBy s)

private theorem endpoint_bounds {i : DominatingSetInstance} (h : DominatingSet.WellFormed i)
    {v : ℕ} (hv : v ∈ endpoints i.2.1) : v < i.1 := by
  rcases List.mem_append.mp hv with hv | hv <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  · exact (h.2 e he).1
  · exact (h.2 e he).2.1

private theorem accepts_complete {i : DominatingSetInstance} (hw : WellFormed i)
    {s : Finset (Fin i.1)} (hk : s.card ≤ i.2.2) (dom : (Graph i).IsDominating s) :
    Accepts i (certificate i s) := by
  classical
  obtain ⟨base, pos, cap, tri, perfect⟩ := hw
  have tests := (local_criteria i (endpoints i.2.1) (fun _ h => endpoint_bounds base h)
    (fun _ he => ends_mem he)).mpr ⟨tri, perfect⟩
  refine ⟨base, pos, Nat.not_lt.mpr cap, fun _ h => endpoint_bounds base h, fun _ h => ends_mem h,
    tests.1, tests.2, Finset.nodup_toList _, rfl, ?_, ?_⟩
  · have hc := card_add_card_compl s
    simp only [omittedBy, length_toList, card_image_of_injective _ Fin.val_injective,
      Fintype.card_fin] at hc ⊢
    omega
  · intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_image.mp (mem_toList.mp hv)
    obtain ⟨u, hu, hut⟩ := (dom t).resolve_left (mem_compl.mp ht)
    refine ⟨t.isLt, u.val, ?_, fun ho => (mem_omittedBy s u).mp ho hu, (edge_iff ..).mp hut⟩
    rcases hut.2 with he | he
    · exact (ends_mem he).1
    · exact (ends_mem he).2

private noncomputable def certBound : Polynomial ℕ :=
  Polynomial.C 20 * (Polynomial.X + 1) ^ 2

private theorem certificate_size {x : (List Bool)} {i : DominatingSetInstance}
    (hx : bitDecode x = some i) (base : DominatingSet.WellFormed i)
    {s : Finset (Fin i.1)} (dom : (Graph i).IsDominating s) :
    (bitEncode (certificate i s)).length ≤ certBound.eval x.length := by
  classical
  let vs := endpoints i.2.1
  let omitted := omittedBy s
  have hlen : vs.length ≤ 2 * x.length := by
    have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
    simpa only [vs, endpoints, List.length_append, List.length_map, Nat.two_mul] using
      Nat.add_le_add he he
  have sub : sᶜ.image Fin.val ⊆ vs.toFinset := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
    obtain ⟨u, _, hu⟩ := (dom t).resolve_left (mem_compl.mp ht)
    exact List.mem_toFinset.mpr (hu.2.elim (fun h => (ends_mem h).2) (fun h => (ends_mem h).1))
  have olen : omitted.length ≤ vs.length := by
    exact (length_toList _).le.trans ((card_le_card sub).trans (List.toFinset_card_le vs))
  have bits : i.1.size ≤ x.length + 1 := by
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
    have hn : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hx).1
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hn,
      BinaryNatEncoding.length_encodeNat] at h
    have := length_frames x
    omega
  have listBound (ys : List ℕ) (l : ys.length ≤ 2 * x.length) (b : ∀ v ∈ ys, v < i.1) :
      (bitEncode ys).length ≤ (2 * x.length) * (2 * (x.length + 1) + 1) :=
    (list_nat_encode_length_le ys (x.length + 1) fun v hv =>
      (Nat.size_le_size (b v hv).le).trans bits).trans (Nat.mul_le_mul_right _ l)
  have vsize := listBound vs hlen (fun _ hv => endpoint_bounds base hv)
  have osize := listBound omitted (olen.trans hlen) (by
    intro v hv
    obtain ⟨u, _, rfl⟩ := mem_image.mp (mem_toList.mp hv)
    exact u.isLt)
  have msize : omitted.length.size ≤ 2 * x.length :=
    (Nat.size_le.mpr (Nat.lt_two_pow_self (n := omitted.length))).trans (olen.trans hlen)
  change (delimit (bitEncode vs) ++
    (delimit (bitEncode omitted.length) ++ bitEncode omitted)).length ≤ certBound.eval x.length
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, certBound,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

private def verify (q : (List Bool) × (List Bool)) : Bool :=
  let raw := delimit q.1 ++ q.2
  (bitDecode (α := DominatingSetInstance × Certificate) raw).isSome && checkCert.run raw

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have edges := polyDecodable_list (polyDecodable_prod hn hn)
  have hi := polyDecodable_prod hn (polyDecodable_prod edges hn)
  have hc := polyDecodable_prod hl (polyDecodable_prod hn hl)
  have unpack : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have raw := polyPack (polyFirstFrame.comp unpack) (polyAfterFrame.comp unpack)
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (polyDecodable_prod hi hc _ raw) (raw.comp checkCert.poly))
  rintro ⟨x, w⟩
  simp [verify, show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    StreamScan.unframeBits_encode]

private theorem verify_iff (x w : (List Bool)) : verify (x, w) = true ↔
    ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accepts i c := by
  unfold verify
  dsimp only
  have pair : bitDecode (α := DominatingSetInstance × Certificate) (delimit x ++ w) =
      (bitDecode x).bind (fun i => (bitDecode w).map (fun c => (i, c))) := by
    rw [bitDecode_prod_eq, undelimit_delimit]
    rfl
  cases hx : bitDecode (α := DominatingSetInstance) x <;>
    cases hw : bitDecode (α := Certificate) w <;> simp [pair, hx, hw, checkCert.correct]

/-- **DOMINATING SET on domination perfect triangle-free graphs belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem dominatingSetDominationPerfectTriangleFree_mem_NP :
    dominatingSetDominationPerfectTriangleFreeDec ∈ Cslib.Complexity.NP := by
  refine ⟨certBound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DominatingSetInstance) x with
  | none => simp [dominatingSetDominationPerfectTriangleFreeDec, hx, verify_iff]
  | some i =>
    simp only [dominatingSetDominationPerfectTriangleFreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, s, hk, hd⟩
      exact ⟨_, certificate_size hx hw.1 hd,
        (verify_iff ..).mpr ⟨i, _, hx, bitDecode_bitEncode _, accepts_complete hw hk hd⟩⟩
    · rintro ⟨w, _, hv⟩
      obtain ⟨j, c, hj, _, h⟩ := (verify_iff ..).mp hv
      obtain rfl := Option.some.inj (hx.symm.trans hj)
      exact accepts_sound h

end MetaMathlibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFree

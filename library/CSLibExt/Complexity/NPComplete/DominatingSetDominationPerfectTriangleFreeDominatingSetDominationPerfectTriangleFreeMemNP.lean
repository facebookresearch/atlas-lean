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
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# DOMINATING SET on domination perfect triangle-free graphs belongs to NP

For a triangle-free graph, domination perfectness can be checked on configurations consisting
of an edge and two additional neighbors at each end. The verifier enumerates these configurations
on the endpoints of the edge list. The certificate built from a dominating set lists the vertices
outside it. Each of them is adjacent to a vertex of the set, so this list has at most twice as many
entries as the edge list, even when the binary vertex count encodes many isolated vertices.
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

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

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

private def endpoints (es : (List (ℕ × ℕ))) := es.map Prod.fst ++ es.map Prod.snd

private theorem ends_mem {es : (List (ℕ × ℕ))} {e : ℕ × ℕ} (he : e ∈ es) :
    e.1 ∈ endpoints es ∧ e.2 ∈ endpoints es :=
  ⟨List.mem_append_left _ (List.mem_map_of_mem he),
    List.mem_append_right _ (List.mem_map_of_mem he)⟩

private theorem endpoint_bounds {i : DominatingSetInstance} (h : DominatingSet.WellFormed i)
    {v : ℕ} (hv : v ∈ endpoints i.2.1) : v < i.1 := by
  rcases List.mem_append.mp hv with hv | hv <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  · exact (h.2 e he).1
  · exact (h.2 e he).2.1

-- The certificate `omitted` lists the vertices outside a dominating set. The local tests run over
-- the endpoints of the edge list.
private def Accepts (i : DominatingSetInstance) (omitted : List ℕ) : Prop :=
  DominatingSet.WellFormed i ∧ 0 < i.2.2 ∧ ¬ i.1 < i.2.2 ∧
    LocalTriangles i.2.1 (endpoints i.2.1) ∧ LocalForks i.2.1 (endpoints i.2.1) ∧
    omitted.Nodup ∧ ¬ i.2.2 + omitted.length < i.1 ∧
    ∀ v ∈ omitted, v < i.1 ∧ ∃ u ∈ endpoints i.2.1, u ∉ omitted ∧ related i.2.1 u v

private theorem decide_imp (p q : Prop) [Decidable (p → q)] [Decidable p] [Decidable q] :
    decide (p → q) = (!decide p || decide q) := by
  simp [imp_iff_not_or]

open Classical in
private theorem polyRaw_accepts :
    PolyRaw fun z : DominatingSetInstance × List ℕ => decide (Accepts z.1 z.2) := by
  simp only [Accepts, DominatingSet.WellFormed, LocalTriangles, LocalForks, Forks, CrossChoice,
    Cross, related, endpoints, ne_eq, ← List.dedup_eq_self, Bool.decide_and, Bool.decide_or,
    decide_not, decide_imp, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

private theorem accepts_sound {i : DominatingSetInstance} {omitted : List ℕ}
    (h : Accepts i omitted) : WellFormed i ∧ DominatingSetFeasible i := by
  classical
  obtain ⟨base, pos, cap, tri, fork, nd, budget, reached⟩ := h
  obtain ⟨tf, perfect⟩ := (local_criteria i _ (fun _ => endpoint_bounds base)
    (fun _ => ends_mem)).mp ⟨tri, fork⟩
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
  rw [card_image_of_injective _ Fin.val_injective, List.toFinset_card_of_nodup nd] at size
  refine ⟨⟨base, pos, Nat.le_of_not_gt cap, tf, perfect⟩, offᶜ, ?_, ?_⟩
  · rw [card_compl, Fintype.card_fin, size]
    omega
  · intro v
    by_cases hv : v ∈ off
    · obtain ⟨u, hu, hout, huv⟩ := (reached v.val ((mem_off v).mp hv)).2
      let t : Fin i.1 := ⟨u, endpoint_bounds base hu⟩
      exact .inr ⟨t, mem_compl.mpr fun h => hout ((mem_off t).mp h), (edge_iff i t v).mpr huv⟩
    · exact .inl (mem_compl.mpr hv)

private noncomputable def omittedBy {n : ℕ} (s : Finset (Fin n)) := (sᶜ.image Fin.val).toList

private theorem mem_omittedBy {n : ℕ} (s : Finset (Fin n)) (v : Fin n) :
    v.val ∈ omittedBy s ↔ v ∉ s := by
  constructor
  · intro h
    obtain ⟨t, ht, eq⟩ := mem_image.mp (mem_toList.mp h)
    exact Fin.val_injective eq ▸ mem_compl.mp ht
  · intro h
    exact mem_toList.mpr (mem_image.mpr ⟨v, mem_compl.mpr h, rfl⟩)

private theorem accepts_complete {i : DominatingSetInstance} (hw : WellFormed i)
    {s : Finset (Fin i.1)} (hk : s.card ≤ i.2.2) (dom : (Graph i).IsDominating s) :
    Accepts i (omittedBy s) := by
  classical
  obtain ⟨base, pos, cap, tri, perfect⟩ := hw
  have tests := (local_criteria i (endpoints i.2.1) (fun _ h => endpoint_bounds base h)
    (fun _ he => ends_mem he)).mpr ⟨tri, perfect⟩
  refine ⟨base, pos, Nat.not_lt.mpr cap, tests.1, tests.2, Finset.nodup_toList _, ?_, ?_⟩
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

private theorem omittedBy_size {i : DominatingSetInstance} {s : Finset (Fin i.1)}
    (dom : (Graph i).IsDominating s) :
    (bitEncode (omittedBy s)).length ≤
      2 * (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  have sub : sᶜ.image Fin.val ⊆ (endpoints i.2.1).toFinset := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
    obtain ⟨u, _, hu⟩ := (dom t).resolve_left (mem_compl.mp ht)
    exact List.mem_toFinset.mpr (hu.2.elim (fun h => (ends_mem h).2) (fun h => (ends_mem h).1))
  have len : (omittedBy s).length ≤ 2 * i.2.1.length := by
    refine (length_toList _).le.trans ((card_le_card sub).trans
      ((List.toFinset_card_le _).trans_eq ?_))
    simp [endpoints, Nat.two_mul]
  have edges : i.2.1.length ≤ (bitEncode i).length :=
    (PolyRaw.length_le_encode_list _).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun v hv => ?_).trans
    (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨t, _, rfl⟩ := mem_image.mp (mem_toList.mp hv)
  exact (PolyRaw.length_encode_nat_mono t.isLt.le).trans (PolyRaw.length_encode_fst_le i)

/-- **DOMINATING SET on domination perfect triangle-free graphs belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem dominatingSetDominationPerfectTriangleFree_mem_NP :
    dominatingSetDominationPerfectTriangleFreeDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i : DominatingSetInstance => WellFormed i ∧ DominatingSetFeasible i) (fun x => ?_)
    polyRaw_accepts (fun _ _ h => accepts_sound (of_decide_eq_true h))
    (Polynomial.C 2 * Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · unfold dominatingSetDominationPerfectTriangleFreeDec
    cases bitDecode (α := DominatingSetInstance) x <;> simp
  · rintro i ⟨hw, s, hk, hd⟩
    exact ⟨omittedBy s, decide_eq_true (accepts_complete hw hk hd),
      by simpa using omittedBy_size hd⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFree

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartiteDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# INDEPENDENT SET on total graphs of bipartite graphs belongs to NP

Only endpoints of listed edges need labels. Mark the root vertices among these endpoints,
mark one colour class, and recognise each edge vertex by its two root neighbours. Unlisted
vertices are isolated root vertices. To certify the independent set, give a vertex cover with
distinct slots in the interval `[K,n)`. This avoids both listing isolated vertices and doing
arithmetic with the binary vertex count in the verifier.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartite

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def total {V : Type} (H : SimpleGraph V) : SimpleGraph (V ⊕ H.edgeSet) :=
  (H ⊕g H.lineGraph) ⊔ SimpleGraph.fromRel fun u v =>
    ∃ (x : V) (e : H.edgeSet), u = .inl x ∧ v = .inr e ∧ x ∈ e.val

private theorem roots {V : Type} {H : SimpleGraph V} {x y : V} :
    (total H).Adj (.inl x) (.inl y) ↔ H.Adj x y := by simp [total]

private theorem incident {V : Type} {H : SimpleGraph V} {x : V} {e : H.edgeSet} :
    (total H).Adj (.inl x) (.inr e) ↔ x ∈ e.val := by simp [total]

private theorem line {V : Type} {H : SimpleGraph V} {e f : H.edgeSet} :
    (total H).Adj (.inr e) (.inr f) ↔ e ≠ f ∧ ∃ x, x ∈ e.val ∧ x ∈ f.val := by
  simp [total, SimpleGraph.lineGraph_adj_iff_exists]

/-- `R` lists active root vertices, `T` the edge vertices and `B` one colour class. The
root neighbours of an edge vertex determine it uniquely. -/
private def layout {V : Type} (A : V → V → Prop) (R T B : V → Prop) : Prop :=
  (∀ x, R x → ¬ T x) ∧
  (∀ x, R x → ∀ y, R y → A x y →
    (B x ↔ ¬ B y) ∧ ∃ z, T z ∧ ∀ u, R u → (A u z ↔ u = x ∨ u = y)) ∧
  (∀ z, T z → ∃ x, R x ∧ ∃ y, R y ∧ A x y ∧ ∀ u, R u → (A u z ↔ u = x ∨ u = y)) ∧
  (∀ z, T z → ∀ w, T w →
    ((∀ u, R u → (A u z ↔ A u w)) → z = w) ∧
    (A z w ↔ z ≠ w ∧ ∃ u, R u ∧ A u z ∧ A u w))

/-- Reconstruct the root on all non-edge vertices, including those absent from the lists. -/
private theorem recover {n : ℕ} {G : SimpleGraph (Fin n)} {R T B : Fin n → Prop}
    (cover : ∀ x y, G.Adj x y → R x ∨ T x) (h : layout G.Adj R T B) :
    ∃ m, ∃ H : SimpleGraph (Fin m), H.IsBipartite ∧ Nonempty (G ≃g total H) := by
  classical
  obtain ⟨disj, edge, ends, pairs⟩ := h
  let m := Fintype.card {x // ¬ T x}
  let i : Fin m ≃ {x // ¬ T x} := (Fintype.equivFin _).symm
  let r (a : Fin m) := (i a).val
  let H := G.comap r
  have ri : Function.Injective r := fun _ _ h => i.injective (Subtype.ext h)
  have rr (x) (hx : R x) : ∃ a, r a = x := by
    obtain ⟨a, ha⟩ := i.surjective ⟨x, disj x hx⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  have active {a y} (h : G.Adj (r a) y) : R (r a) := (cover _ _ h).resolve_right (i a).2
  refine ⟨m, H, ⟨SimpleGraph.Coloring.mk (fun a => if B (r a) then 0 else 1) ?_⟩, ?_⟩
  · intro a b hab
    have hab' : G.Adj (r a) (r b) := hab
    have hc := (edge _ (active hab') _ (active hab'.symm) hab').1
    split_ifs <;> first | decide | tauto
  have hex (e : H.edgeSet) : ∃ z : {x // T x}, ∀ a, G.Adj (r a) z.val ↔ a ∈ e.val := by
    obtain ⟨⟨a, b⟩, hab⟩ := e
    have h : G.Adj (r a) (r b) := hab
    obtain ⟨z, hz, he⟩ := (edge _ (active h) _ (active h.symm) h).2
    refine ⟨⟨z, hz⟩, fun u => ?_⟩
    change G.Adj (r u) z ↔ u ∈ s(a, b)
    rw [Sym2.mem_iff, ← ri.eq_iff (a := u) (b := a), ← ri.eq_iff (a := u) (b := b)]
    by_cases hu : R (r u)
    · exact he _ hu
    · exact iff_of_false (fun hu' => hu (active hu')) (by
        rintro (ha | hb)
        · exact hu (ha.symm ▸ active h)
        · exact hu (hb.symm ▸ active h.symm))
  choose t ht using hex
  have ti : Function.Injective t := by
    intro e f hef
    exact Subtype.ext (Sym2.ext fun a => by rw [← ht, ← ht, hef])
  have ts : Function.Surjective t := by
    intro z
    obtain ⟨x, hx, y, hy, hxy, hu⟩ := ends _ z.2
    obtain ⟨a, rfl⟩ := rr x hx
    obtain ⟨b, rfl⟩ := rr y hy
    let e : H.edgeSet := ⟨s(a, b), hxy⟩
    refine ⟨e, Subtype.ext ((pairs _ (t e).2 _ z.2).1 fun u h => ?_)⟩
    obtain ⟨c, rfl⟩ := rr u h
    rw [ht, hu _ h]
    exact Sym2.mem_iff.trans (or_congr ri.eq_iff.symm ri.eq_iff.symm)
  let j := Equiv.ofBijective t ⟨ti, ts⟩
  let f := ((i.sumCongr j).trans (Equiv.sumComm _ _)).trans (Equiv.sumCompl T)
  suffices ∀ x y, G.Adj (f x) (f y) ↔ (total H).Adj x y from
    ⟨(show total H ≃g G from ⟨f, this _ _⟩).symm⟩
  rintro (a | e) (b | d)
  · exact (roots (H := H) (x := a) (y := b)).symm
  · exact (ht d a).trans incident.symm
  · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := total H)]
    exact (ht e b).trans incident.symm
  · refine (pairs _ (t e).2 _ (t d).2).2.trans (Iff.trans ?_ line.symm)
    refine and_congr (not_congr (Subtype.val_injective.comp ti).eq_iff) ⟨?_, ?_⟩
    · rintro ⟨u, hu, he, hd⟩
      obtain ⟨a, rfl⟩ := rr u hu
      exact ⟨a, (ht e a).mp he, (ht d a).mp hd⟩
    · rintro ⟨a, he, hd⟩
      exact ⟨r a, active ((ht e a).mpr he), (ht e a).mpr he, (ht d a).mpr hd⟩

/-- Restrict a total-graph labelling to a set containing every endpoint. -/
private theorem label {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (S : Finset (Fin n)) (active : ∀ x y, G.Adj x y → x ∈ S)
    (hc : H.IsBipartite) (f : total H ≃g G) :
    ∃ R T B : Finset (Fin n), R ⊆ S ∧ T ⊆ S ∧ B ⊆ S ∧
      (∀ x ∈ S, x ∈ R ∨ x ∈ T) ∧ layout G.Adj (· ∈ R) (· ∈ T) (· ∈ B) := by
  classical
  obtain ⟨C⟩ := hc
  let r (a : Fin m) := f (.inl a)
  let t (e : H.edgeSet) := f (.inr e)
  let R := S.filter fun x => ∃ a, r a = x
  let T := S.filter fun x => ∃ e, t e = x
  let B := S.filter fun x => ∃ a, r a = x ∧ C a = 0
  have ri : Function.Injective r := f.injective.comp Sum.inl_injective
  have ti : Function.Injective t := f.injective.comp Sum.inr_injective
  have ha (a b) : G.Adj (r a) (r b) ↔ H.Adj a b := f.map_adj_iff.trans roots
  have hi (a e) : G.Adj (r a) (t e) ↔ a ∈ e.val := f.map_adj_iff.trans incident
  have hr {a e} (h : a ∈ e.val) : r a ∈ R :=
    Finset.mem_filter.mpr ⟨active _ _ ((hi a e).mpr h), a, rfl⟩
  have hb (a) (h : r a ∈ R) : r a ∈ B ↔ C a = 0 := by
    simp [B, (Finset.mem_filter.mp h).1, ri.eq_iff]
  have he (a b) (h : H.Adj a b) :
      ∀ u ∈ R, G.Adj u (t ⟨s(a, b), h⟩) ↔ u = r a ∨ u = r b := by
    intro u hu
    obtain ⟨c, rfl⟩ := (Finset.mem_filter.mp hu).2
    rw [hi, ri.eq_iff, ri.eq_iff]
    exact Sym2.mem_iff
  refine ⟨R, T, B, Finset.filter_subset .., Finset.filter_subset .., Finset.filter_subset ..,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a | e, rfl⟩ := f.surjective x
    · exact .inl (Finset.mem_filter.mpr ⟨hx, a, rfl⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨hx, e, rfl⟩)
  · intro x h₁ h₂
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨e, he⟩ := (Finset.mem_filter.mp h₂).2
    exact Sum.inr_ne_inl (f.injective he)
  · intro x hx y hy h
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨b, rfl⟩ := (Finset.mem_filter.mp hy).2
    have hab := (ha a b).mp h
    let e : H.edgeSet := ⟨s(a, b), hab⟩
    refine ⟨?_, t e, Finset.mem_filter.mpr ⟨?_, e, rfl⟩, he a b hab⟩
    · change r a ∈ B ↔ r b ∉ B
      rw [hb a hx, hb b hy]
      have hne := C.valid hab
      omega
    · exact active _ _ ((hi a e).mpr (Sym2.mem_mk_left _ _)).symm
  · intro z hz
    obtain ⟨⟨⟨a, b⟩, h⟩, rfl⟩ := (Finset.mem_filter.mp hz).2
    exact ⟨r a, hr (e := ⟨s(a, b), h⟩) (Sym2.mem_mk_left _ _),
      r b, hr (e := ⟨s(a, b), h⟩) (Sym2.mem_mk_right _ _), (ha a b).mpr h, he a b h⟩
  · intro z hz w hw
    obtain ⟨e, rfl⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨d, rfl⟩ := (Finset.mem_filter.mp hw).2
    constructor
    · intro h
      apply congrArg t
      apply Subtype.ext
      exact Sym2.ext fun a => ⟨fun ha => (hi a d).mp ((h _ (hr ha)).mp ((hi a e).mpr ha)),
        fun ha => (hi a e).mp ((h _ (hr ha)).mpr ((hi a d).mpr ha))⟩
    · refine (f.map_adj_iff.trans line).trans (and_congr (not_congr ti.eq_iff.symm) ?_)
      constructor
      · rintro ⟨a, h₁, h₂⟩
        exact ⟨r a, hr h₁, (hi a e).mpr h₁, (hi a d).mpr h₂⟩
      · rintro ⟨u, hu, h₁, h₂⟩
        obtain ⟨a, rfl⟩ := (Finset.mem_filter.mp hu).2
        exact ⟨a, (hi a e).mp h₁, (hi a d).mp h₂⟩

/-! ### The certificate as a bounded formula over lists -/

private abbrev Instance := IndependentSetTotalGraphBipartiteInstance
private abbrev Pairs := List (ℕ × ℕ)
private abbrev Cert := Pairs × List ℕ × List ℕ × List ℕ × Pairs

private def linked (es : Pairs) (x y : ℕ) : Prop :=
  x ≠ y ∧ ((x, y) ∈ es ∨ (y, x) ∈ es)

/-- The first field supplies an `n`-colouring to the existing graph-format check. The final
list assigns cover vertices to slots; repeated assignments do not increase capacity. -/
private def passes (i : Instance) (c : Cert) : Prop :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 = true ∧
  i.2.2 ≠ 0 ∧ ¬ i.1 < i.2.2 ∧
  (∀ x ∈ c.2.1, x < i.1) ∧ (∀ x ∈ c.2.2.1, x < i.1) ∧
  (∀ e ∈ i.2.1, (e.1 ∈ c.2.1 ∨ e.1 ∈ c.2.2.1) ∧ (e.2 ∈ c.2.1 ∨ e.2 ∈ c.2.2.1)) ∧
  layout (linked i.2.1) (· ∈ c.2.1) (· ∈ c.2.2.1) (· ∈ c.2.2.2.1) ∧
  (∀ e ∈ i.2.1, ∃ p ∈ c.2.2.2.2, p.1 = e.1 ∨ p.1 = e.2) ∧
  (∀ p ∈ c.2.2.2.2, ¬ p.2 < i.2.2 ∧ p.2 < i.1 ∧
    ∀ q ∈ c.2.2.2.2, p.2 = q.2 → p.1 = q.1)

private theorem layout_fin {n : ℕ} {R T : List ℕ} (B : List ℕ) (es : Pairs)
    (hr : ∀ x ∈ R, x < n) (ht : ∀ x ∈ T, x < n) :
    layout (linked es) (· ∈ R) (· ∈ T) (· ∈ B) ↔
      layout (Cslib.Complexity.Karp.edgeGraph n es).Adj (fun x => x.val ∈ R)
        (fun x => x.val ∈ T) (fun x => x.val ∈ B) := by
  have al {l : List ℕ} (h : ∀ x ∈ l, x < n) (P : ℕ → Prop) :
      (∀ x ∈ l, P x) ↔ ∀ x : Fin n, x.val ∈ l → P x.val :=
    ⟨fun H x => H x.val, fun H x hx => H ⟨x, h x hx⟩ hx⟩
  have ex {l : List ℕ} (h : ∀ x ∈ l, x < n) (P : ℕ → Prop) :
      (∃ x ∈ l, P x) ↔ ∃ x : Fin n, x.val ∈ l ∧ P x.val :=
    ⟨fun ⟨x, hx, hp⟩ => ⟨⟨x, h x hx⟩, hx, hp⟩, fun ⟨x, hx, hp⟩ => ⟨x, hx, hp⟩⟩
  simp only [layout, al hr, al ht, ex hr, ex ht, linked, Cslib.Complexity.Karp.edgeGraph,
    SimpleGraph.fromRel_adj, ne_eq, Fin.val_inj]

private theorem sound {i : Instance} {c : Cert} (h : passes i c) :
    WellFormed i ∧ IndependentSetTotalGraphBipartiteFeasible i := by
  classical
  obtain ⟨n, es, k⟩ := i
  obtain ⟨cs, R, T, B, L⟩ := c
  obtain ⟨gc, hk, hkn, hr, ht, hd, hl, cov, slots⟩ := h
  dsimp only at gc hk hkn hr ht hd hl cov slots
  have hw := (GraphColoring.Verification.sound gc).1
  refine ⟨⟨hw, recover ?_ ((layout_fin B es hr ht).mp hl), Nat.pos_of_ne_zero hk,
    le_of_not_gt hkn⟩, ?_⟩
  · intro x y hxy
    rcases hxy.2 with h | h
    · exact (hd _ h).1
    · exact (hd _ h).2
  let U := Finset.univ.filter fun x : Fin n => ∃ p ∈ L, p.1 = x.val
  have pick (x : U) : ∃ p ∈ L, p.1 = x.val.val := (Finset.mem_filter.mp x.2).2
  choose p hp hv using pick
  have cap (x : U) : k ≤ (p x).2 ∧ (p x).2 < n :=
    ⟨le_of_not_gt (slots _ (hp x)).1, (slots _ (hp x)).2.1⟩
  let slot (x : U) : Fin (n - k) := ⟨(p x).2 - k, by have := cap x; omega⟩
  have inj : Function.Injective slot := by
    intro x y hxy
    have hs : (p x).2 - k = (p y).2 - k := congrArg Fin.val hxy
    have hx := cap x
    have hy := cap y
    apply Subtype.ext
    apply Fin.ext
    rw [← hv x, ← hv y]
    exact (slots _ (hp x)).2.2 _ (hp y) (by omega)
  have hU : U.card ≤ n - k := by simpa using Fintype.card_le_of_injective slot inj
  refine ⟨Uᶜ, ?_, ?_⟩
  · simp only [Finset.card_compl, Fintype.card_fin]
    omega
  · intro x hx y hy _ hxy
    have nx := Finset.mem_compl.mp hx
    have ny := Finset.mem_compl.mp hy
    have mem (a : Fin n) (p) (hp : p ∈ L) (he : p.1 = a.val) : a ∈ U :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, he⟩
    rcases hxy.2 with h | h
    · obtain ⟨q, hq, he | he⟩ := cov _ h
      · exact nx (mem _ q hq he)
      · exact ny (mem _ q hq he)
    · obtain ⟨q, hq, he | he⟩ := cov _ h
      · exact ny (mem _ q hq he)
      · exact nx (mem _ q hq he)

/-- Vertex names and slots take at most `n.size` bits. The auxiliary colours are bounded
by twice the number of edges. Together these give a quadratic bound in the input length. -/
private theorem short {x : List Bool} {n k : ℕ} {es : Pairs}
    (hx : bitDecode x = some (n, es, k)) {cs : Pairs} {R T B : List ℕ} {L : Pairs}
    (hc : cs.length = es.length) (hcs : ∀ p ∈ cs, p.1 < 2 * es.length ∧ p.2 < 2 * es.length)
    (hr : R.length ≤ 2 * es.length) (ht : T.length ≤ 2 * es.length)
    (hb : B.length ≤ 2 * es.length) (hl : L.length ≤ 2 * es.length)
    (r : ∀ v ∈ R, v < n) (t : ∀ v ∈ T, v < n) (b : ∀ v ∈ B, v < n)
    (l : ∀ p ∈ L, p.1 < n ∧ p.2 < n) :
    (bitEncode ((cs, R, T, B, L) : Cert)).length ≤ 80 * (x.length + 1) ^ 2 := by
  have hm := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨u, v, rfl, hu, -⟩ := decoded_pair_parts hx
    have he : Computability.decodeNat u = n := Option.some.inj hu
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le u
    simp only [List.length_append, length_delimit]
    omega
  have hv (V : List ℕ) (h : V.length ≤ 2 * es.length) (h' : ∀ v ∈ V, v < n) :
      (bitEncode V).length ≤ 2 * x.length * (2 * (x.length + 1) + 1) :=
    (list_nat_encode_length_le V n.size fun v hv => Nat.size_le_size (h' v hv).le).trans
      (Nat.mul_le_mul (by omega) (by omega))
  have hp : (bitEncode L).length ≤ L.length * (6 * n.size + 3) := by
    rw [GraphColoring.Verification.encoded_pairs_length]
    clear hl
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := l a (by simp)
      have h₁ := Nat.size_le_size ha.1.le
      have h₂ := Nat.size_le_size ha.2.le
      have hs := ih fun p h => l p (List.mem_cons_of_mem _ h)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      omega
  have hp' := hp.trans (Nat.mul_le_mul (show L.length ≤ 2 * x.length by omega)
    (show 6 * n.size + 3 ≤ 6 * (x.length + 1) + 3 by omega))
  have hg := GraphColoring.Verification.witness_length_le cs _ hcs
  have hg' := hg.trans (Nat.mul_le_mul (show cs.length ≤ x.length by omega)
    (show 6 * (2 * es.length) + 3 ≤ 6 * (2 * x.length) + 3 by omega))
  have hR := hv R hr r
  have hT := hv T ht t
  have hB := hv B hb b
  change (delimit (bitEncode cs) ++ (delimit (bitEncode R) ++ (delimit (bitEncode T) ++
    (delimit (bitEncode B) ++ bitEncode L)))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

private theorem complete {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : IndependentSetTotalGraphBipartiteFeasible i) :
    ∃ c : Cert, (bitEncode c).length ≤ 80 * (x.length + 1) ^ 2 ∧ passes i c := by
  classical
  obtain ⟨n, es, k⟩ := i
  obtain ⟨hw, ⟨m, H, hc, ⟨f⟩⟩, hk, hkn⟩ := hw
  obtain ⟨s, hs, hind⟩ := hf
  dsimp only at hw hk hkn hs
  obtain ⟨cs, gc, len, small⟩ := GraphColoring.Verification.complete
    (n := n) (K := n) (es := es) hw (by
      simpa [GraphColoring.GraphColoringFeasible] using
        (GraphColoring.Graph (n, es, n)).colorable_of_fintype)
  let D := es.map Prod.fst ++ es.map Prod.snd
  let S := Finset.univ.filter fun v : Fin n => v.val ∈ D
  have size : S.card ≤ 2 * es.length := by
    have le : S.card ≤ D.toFinset.card := Finset.card_le_card_of_injOn Fin.val
      (fun _ h => List.mem_toFinset.mpr (Finset.mem_filter.mp h).2) Fin.val_injective.injOn
    simpa [D, two_mul] using le.trans (List.toFinset_card_le D)
  have ends {a b : Fin n} (h : (a.val, b.val) ∈ es) : a ∈ S ∧ b ∈ S := by
    simp only [S, D, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append]
    exact ⟨.inl (List.mem_map_of_mem h), .inr (List.mem_map_of_mem h)⟩
  have active (a b) (h : (Graph (n, es, k)).Adj a b) : a ∈ S := by
    rcases h.2 with h | h
    · exact (ends h).1
    · exact (ends h).2
  obtain ⟨R, T, B, hR, hT, hB, cover, hl⟩ := label S active hc f.symm
  let names (V : Finset (Fin n)) := V.toList.map Fin.val
  have mem (V : Finset (Fin n)) (a : Fin n) : a.val ∈ names V ↔ a ∈ V := by
    simp [names, Fin.val_inj]
  have lt (V : Finset (Fin n)) : ∀ a ∈ names V, a < n := by
    intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact v.isLt
  have bound (V : Finset (Fin n)) (h : V ⊆ S) : (names V).length ≤ 2 * es.length := by
    simpa [names] using (Finset.card_le_card h).trans size
  let U := S \ s
  have cap : U.card ≤ n - k := by
    have hu : U ⊆ sᶜ := fun _ h => Finset.mem_compl.mpr (Finset.mem_sdiff.mp h).2
    have h := Finset.card_le_card hu
    rw [Finset.card_compl, Fintype.card_fin] at h
    omega
  let entry (u : U) := (u.val.val, k + (U.equivFin u).val)
  let L := U.attach.toList.map entry
  have slot (u : U) : k ≤ (entry u).2 ∧ (entry u).2 < n := by
    have := (U.equivFin u).isLt
    simp only [entry]
    omega
  have valid (p) (hp : p ∈ L) : ∃ u : U, entry u = p := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨u, rfl⟩
  refine ⟨(cs, names R, names T, names B, L), short hx len small (bound R hR) (bound T hT)
    (bound B hB) ?_ (lt R) (lt T) (lt B) ?_, gc, hk.ne', not_lt.mpr hkn, lt R, lt T,
    ?_, (layout_fin _ _ (lt R) (lt T)).mpr ?_, ?_, ?_⟩
  · simpa [L] using (Finset.card_le_card (Finset.sdiff_subset (s := S) (t := s))).trans size
  · intro p hp
    obtain ⟨u, rfl⟩ := valid p hp
    exact ⟨u.val.isLt, (slot u).2⟩
  · intro e he
    obtain ⟨ha, hb, -⟩ := hw.2 e he
    let a : Fin n := ⟨e.1, ha⟩
    let b : Fin n := ⟨e.2, hb⟩
    obtain ⟨sa, sb⟩ := ends (a := a) (b := b) he
    exact ⟨(or_congr (mem R a) (mem T a)).mpr (cover _ sa),
      (or_congr (mem R b) (mem T b)).mpr (cover _ sb)⟩
  · simpa only [mem, Graph] using hl
  · intro e he
    obtain ⟨ha, hb, hne, -⟩ := hw.2 e he
    let a : Fin n := ⟨e.1, ha⟩
    let b : Fin n := ⟨e.2, hb⟩
    obtain ⟨sa, sb⟩ := ends (a := a) (b := b) he
    have put (u : U) : entry u ∈ L := List.mem_map_of_mem (by simp)
    by_cases h : a ∈ s
    · have ne : a ≠ b := fun h => hne (congrArg Fin.val h)
      have h' : b ∉ s := fun hb => hind h hb ne ⟨ne, .inl he⟩
      let u : U := ⟨b, Finset.mem_sdiff.mpr ⟨sb, h'⟩⟩
      exact ⟨entry u, put u, .inr rfl⟩
    · let u : U := ⟨a, Finset.mem_sdiff.mpr ⟨sa, h⟩⟩
      exact ⟨entry u, put u, .inl rfl⟩
  · intro p hp
    obtain ⟨u, rfl⟩ := valid p hp
    refine ⟨not_lt.mpr (slot u).1, (slot u).2, fun q hq he => ?_⟩
    obtain ⟨v, rfl⟩ := valid q hq
    have huv : u = v := U.equivFin.injective (Fin.ext (Nat.add_left_cancel he))
    rw [huv]

/-! ### Compiling the bounded formula

A field projection need only return *some* representation of its value. In particular, a
noncanonical representation in the input need not be re-encoded. A test is required to be
correct on every successful decode; the outer verifier checks both decodes separately.
-/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyEncode polyDecode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

private abbrev Word := List Bool

section Formula

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reads (f : α → β) : Prop :=
  ∃ g : Word → Word, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → bitDecode (g s) = some (f a)

private def Tests (P : α → Prop) : Prop :=
  ∃ g : Word → Bool, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → (g s = true ↔ P a)

private theorem Reads.input : Reads (fun a : α => a) :=
  ⟨id, polyDecode polyEncode, fun _ _ h => h⟩

private theorem Reads.first {f : α → β × γ} (hf : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, hg.comp polyFirstFrame, fun s a ha => (decode_pair_fields (h s a ha)).1⟩

private theorem Reads.second {f : α → β × γ} (hf : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, hg.comp polyAfterFrame, fun s a ha => (decode_pair_fields (h s a ha)).2⟩

private theorem Reads.pair {f : α → β} {g : α → γ} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => (f a, g a)) := by
  obtain ⟨u, hu, h₁⟩ := hf
  obtain ⟨v, hv, h₂⟩ := hg
  refine ⟨_, polyPack hu hv, fun s a ha => ?_⟩
  simp only [bitDecode_prod_eq, undelimit_delimit, Option.bind_some, h₁ s a ha, h₂ s a ha,
    Option.map_some]

private theorem Reads.zero : Reads (fun _ : α => (0 : ℕ)) :=
  ⟨_, polyConst [], fun _ _ _ => rfl⟩

private theorem Tests.lt {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a < g a) := by
  obtain ⟨u, hu, h₁⟩ := hf
  obtain ⟨v, hv, h₂⟩ := hg
  refine ⟨_, polyNatLt hu hv, fun s a ha => ?_⟩
  rw [decide_eq_true_iff, (Option.some.inj (h₁ s a ha) : Computability.decodeNat (u s) = f a),
    (Option.some.inj (h₂ s a ha) : Computability.decodeNat (v s) = g a)]

private theorem Tests.eq {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a = g a) := by
  obtain ⟨u, hu, h₁⟩ := hf
  obtain ⟨v, hv, h₂⟩ := hg
  refine ⟨_, polyNatEq hu hv, fun s a ha => ?_⟩
  rw [decide_eq_true_iff, (Option.some.inj (h₁ s a ha) : Computability.decodeNat (u s) = f a),
    (Option.some.inj (h₂ s a ha) : Computability.decodeNat (v s) = g a)]

variable {P Q : α → Prop}

private theorem Tests.neg (h : Tests P) : Tests (fun a => ¬ P a) := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨_, polyNotB hg, fun s a ha => ?_⟩
  simp [← h s a ha]

private theorem Tests.conj (h : Tests P) (k : Tests Q) : Tests (fun a => P a ∧ Q a) := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, k⟩ := k
  refine ⟨_, combine Bool.and hf hg, fun s a ha => ?_⟩
  simp only [Bool.and_eq_true, h s a ha, k s a ha]

private theorem Tests.disj (h : Tests P) (k : Tests Q) : Tests (fun a => P a ∨ Q a) := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, k⟩ := k
  refine ⟨_, combine Bool.or hf hg, fun s a ha => ?_⟩
  simp only [Bool.or_eq_true, h s a ha, k s a ha]

private theorem Tests.impl (h : Tests P) (k : Tests Q) : Tests (fun a => P a → Q a) := by
  simpa only [← imp_iff_not_or] using h.neg.disj k

private theorem Tests.iff (h : Tests P) (k : Tests Q) : Tests (fun a => P a ↔ Q a) := by
  simp only [iff_iff_implies_and_implies]
  exact (h.impl k).conj (k.impl h)

private theorem Tests.all {l : α → List β} {p : α → β → Prop}
    (hl : Reads l) (ht : Tests fun q : α × β => p q.1 q.2) :
    Tests (fun a => ∀ b ∈ l a, p a b) := by
  classical
  obtain ⟨f, hf, h⟩ := hl
  obtain ⟨g, hg, k⟩ := ht
  let body (s b : Word) := g (delimit s ++ b)
  have hb : IsPolyTime fun s => body (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hg
  refine ⟨_, polyAllF (P := body) hb (show IsPolyTime (id : Word → Word) from
    polyDecode polyEncode) hf, fun s a ha => ?_⟩
  rw [allF_decode (h s a ha) (Q := fun b => decide (p a b)) ?_]
  · simp
  · intro w b hw
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact k _ (a, b) (by simp only [id_eq, bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, ha, hw, Option.map_some])

private theorem Tests.some {l : α → List β} {p : α → β → Prop}
    (hl : Reads l) (ht : Tests fun q : α × β => p q.1 q.2) :
    Tests (fun a => ∃ b ∈ l a, p a b) := by
  simpa only [not_forall, not_not, exists_prop] using
    (Tests.all (p := fun a b => ¬ p a b) hl ht.neg).neg

private theorem Reads.weaken {f : α → ℕ} (hf : Reads f) :
    Reads (fun q : α × β => f q.1) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hg, fun s a ha => h _ _ (decode_pair_fields ha).1⟩

private theorem Tests.mem {l : α → List ℕ} {f : α → ℕ} (hl : Reads l) (hf : Reads f) :
    Tests (fun a => f a ∈ l a) := by
  simpa using Tests.some (p := fun a b => f a = b) hl (Tests.eq hf.weaken Reads.input.second)

private theorem Tests.edge {l : α → Pairs} {f g : α → ℕ}
    (hl : Reads l) (hf : Reads f) (hg : Reads g) : Tests (fun a => (f a, g a) ∈ l a) := by
  simpa [← Prod.mk.injEq] using
    Tests.some (p := fun a e => e.1 = f a ∧ e.2 = g a) hl
      ((Tests.eq Reads.input.second.first hf.weaken).conj
        (Tests.eq Reads.input.second.second hg.weaken))

private theorem Tests.format {n : α → ℕ} {es cs : α → Pairs}
    (hn : Reads n) (he : Reads es) (hc : Reads cs) :
    Tests (fun a => GraphColoring.Verification.ok (n a) (n a) (es a) (cs a) = true) := by
  obtain ⟨f, hf, h⟩ := hn.pair (he.pair hn)
  obtain ⟨g, hg, k⟩ := hc
  refine ⟨_, (StreamScan.polyPair hf hg).comp GraphColoring.Verification.isPolyTime_gcCheck,
    fun s a ha => ?_⟩
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck, h s a ha, k s a ha]

end Formula

/-- Each quantifier in the expanded check ranges over a projected list. -/
private theorem tests_passes : Tests (fun q : Instance × Cert => passes q.1 q.2) := by
  simp only [passes, layout, linked, ne_eq]
  repeat' first
    | exact Reads.input
    | exact Reads.zero
    | apply Reads.first
    | apply Reads.second
    | apply Tests.format
    | apply Tests.all
    | apply Tests.some
    | apply Tests.edge
    | apply Tests.mem
    | apply Tests.eq
    | apply Tests.lt
    | apply Tests.conj
    | apply Tests.disj
    | apply Tests.iff
    | apply Tests.neg
    | apply Tests.impl

/-- Reject a malformed pair before relying on the formula's behaviour. -/
private def checked (g : Word → Bool) (q : Word × Word) : Bool :=
  let s := delimit q.1 ++ q.2
  (bitDecode (α := Instance × Cert) s).isSome && g s

private theorem checked_poly {g : Word → Bool} (hg : IsPolyTime g) : IsPolyTime (checked g) := by
  have hd : PolyDecodable (Instance × Cert) := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_list | apply polyDecodable_prod
  have bits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have pack := polyPack (polyFirstFrame.comp bits) (polyAfterFrame.comp bits)
  refine polyFromRaw (combine Bool.and (hd _ pack) (pack.comp hg)) fun ⟨x, w⟩ => ?_
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    checked]

private theorem decode_both (x w : Word) :
    bitDecode (α := Instance × Cert) (delimit x ++ w) =
      (bitDecode x).bind fun i => (bitDecode w).map fun c => (i, c) := by
  rw [bitDecode_prod_eq, undelimit_delimit]
  rfl

/-- **INDEPENDENT SET on total graphs of bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem independentSetTotalGraphBipartite_mem_NP :
    independentSetTotalGraphBipartiteDec ∈ Cslib.Complexity.NP := by
  obtain ⟨g, hg, spec⟩ := tests_passes
  refine ⟨Polynomial.C 80 * (Polynomial.X + 1) ^ 2, checked g, checked_poly hg, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [independentSetTotalGraphBipartiteDec, hx, checked, decode_both]
  | some i =>
    simp only [independentSetTotalGraphBipartiteDec, hx, decide_eq_true_eq, checked,
      Bool.and_eq_true, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have paired {w : Word} {c : Cert} (h : bitDecode w = some c) :
        bitDecode (delimit x ++ w) = some (i, c) := by simp [decode_both, hx, h]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, bound, hc⟩ := complete hx hw hf
      have hd := paired (bitDecode_bitEncode c)
      exact ⟨bitEncode c, bound, by rw [hd]; rfl, (spec _ _ hd).mpr hc⟩
    · rintro ⟨w, _, hd, hg⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [decode_both, hx, hw] at hd
      | some c => exact sound ((spec _ _ (paired hw)).mp hg)

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartite

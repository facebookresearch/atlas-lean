/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartiteDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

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
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le size_le_self)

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
  have hp : (bitEncode L).length ≤ 2 * x.length * (2 * (3 * (x.length + 1) + 1) + 1) := by
    refine (length_bitEncode_list_le (m := 3 * (x.length + 1) + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    intro p h
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := Nat.size_le_size (l p h).1.le
    have := Nat.size_le_size (l p h).2.le
    omega
  have hg : (bitEncode cs).length ≤ x.length * (2 * (6 * x.length + 1) + 1) := by
    refine (length_bitEncode_list_le (m := 6 * x.length + 1) ?_).trans
      (Nat.mul_le_mul_right _ (hc.trans_le hm))
    intro p h
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    obtain ⟨ha, hb⟩ := hcs p h
    have := size_le_self p.1
    have := size_le_self p.2
    omega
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

open DecodedInputTests

/-- Each quantifier in the expanded check ranges over a projected list. -/
private theorem tests_passes : Checks (fun q : Instance × Cert => passes q.1 q.2) := by
  simp only [passes, layout, show linked = joins from rfl, ne_eq, iff_iff_implies_and_implies]
  repeat' first
    | exact Reads.self
    | exact Reads.const (0 : ℕ)
    | apply Reads.fst
    | apply Reads.snd
    | apply Checks.colour
    | apply Checks.all
    | apply Checks.any
    | apply Checks.joins
    | apply Checks.mem
    | apply Checks.eq
    | apply Checks.lt
    | apply Checks.and
    | apply Checks.or
    | apply Checks.not
    | apply Checks.imp

/-- **INDEPENDENT SET on total graphs of bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem independentSetTotalGraphBipartite_mem_NP :
    independentSetTotalGraphBipartiteDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hp := polyDecodable_list (polyDecodable_prod hn hn)
  have hl := polyDecodable_list hn
  have hi : PolyDecodable Instance := polyDecodable_prod hn (polyDecodable_prod hp hn)
  have hc : PolyDecodable Cert := polyDecodable_prod hp (polyDecodable_prod hl
    (polyDecodable_prod hl (polyDecodable_prod hl hp)))
  refine mem_NP_of_checks (check := passes)
    (good := fun i => WellFormed i ∧ IndependentSetTotalGraphBipartiteFeasible i)
    hi hc (Polynomial.C 80 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    tests_passes (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Instance) x <;> simp [independentSetTotalGraphBipartiteDec, hx]
  · obtain ⟨c, bound, hc⟩ := complete hx h.1 h.2
    exact ⟨c, hc, by simpa using bound⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartite

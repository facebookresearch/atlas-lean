/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ZeroForcingNumberDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# ZERO FORCING NUMBER belongs to NP

A certificate lists, for each vertex `v` outside a zero forcing set `S`, a triple `(v, t, u)`: the
vertex, a stage `t` and a neighbor `u` that forces `v`. The check `check i c` asks that the
instance `(n, E, K)` is well formed, that the first entries of the triples are distinct, that
`n ≤ K + |c|`, and that for each triple `(v, t, u)` the vertices `u` and `v` are joined by an edge,
and every triple of `u`, or of a neighbor of `u` other than `v`, has a stage below `t`. The set `S`
is not listed: it is the set of the vertices below `n` that have no triple. Since `n` is written in
binary, listing `S` could take exponentially many entries, while every vertex outside `S` is an
endpoint of an edge.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance and the
  zero forcing set of the vertices below `n` that have no triple, which has at most `K` vertices;
  conversely, a well-formed instance with a zero forcing set `S` of at most `K` vertices passes
  the certificate whose stages rank the rounds of forcing in which the vertices outside `S` turn
  black (`Stage`).
* For a yes-instance with canonical encoding of length `m`, `check_complete` gives an accepted
  certificate with at most `2 |E|` triples. Its encoding has at most `m (4m + 1)` bits: each
  vertex label is below `n` and each stage is at most `2 |E|`.
* `zeroForcingNumber_mem_NP` applies `mem_NP_of_polyRaw` to `check`. The check tests the edge
  list directly, and the shared verifier handles decoding and canonicalization.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le
  length_le_length_bitEncode size_le_self)

/-! ### The check on decoded instances -/

/-- The certificate: a triple `(v, t, u)` for each vertex `v` outside the zero forcing set, with
its stage `t` and the vertex `u` that forces it. -/
private abbrev Certificate := List (ℕ × ℕ × ℕ)

/-- `(u, v)` or `(v, u)` is an entry of the edge list `E`. -/
private def edgeIn (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  decide ((u, v) ∈ E ∨ (v, u) ∈ E)

/-- Every triple of the vertex `w` has a stage below `t`. -/
private def settled (c : Certificate) (w t : ℕ) : Bool :=
  c.all fun d => !decide (d.1 = w) || decide (d.2.1 < t)

/-- The conditions of an edge `e` for a triple `(v, t, u)`: when `e` joins `u` to a vertex other
than `v`, every triple of that vertex has a stage below `t`. -/
private def edgeCond (c : Certificate) (v t u : ℕ) (e : ℕ × ℕ) : Bool :=
  (!(decide (e.1 = u) && !decide (e.2 = v)) || settled c e.2 t) &&
    (!(decide (e.2 = u) && !decide (e.1 = v)) || settled c e.1 t)

/-- A triple `(v, t, u)`: an edge joins `u` and `v`, and every triple of `u`, or of a neighbor of
`u` other than `v`, has a stage below `t`. -/
private def entryOk (E : List (ℕ × ℕ)) (c : Certificate) (d : ℕ × ℕ × ℕ) : Bool :=
  edgeIn E d.2.2 d.1 && settled c d.2.2 d.2.1 && E.all (edgeCond c d.1 d.2.1 d.2.2)

/-- Test the edge-list condition in `zeroForcingNumberDec`: endpoints below `n`, no loops,
and no repeated edges in either orientation. -/
private def edgesOk (n : ℕ) (E : List (ℕ × ℕ)) : Bool :=
  decide (E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E)

/-- The check of a certificate against a decoded instance. -/
private def check (i : ℕ × List (ℕ × ℕ) × ℕ) (c : Certificate) : Bool :=
  edgesOk i.1 i.2.1 && c.all (entryOk i.2.1 c) &&
    decide (c.map Prod.fst).Nodup && decide (i.1 ≤ i.2.2 + c.length)

/-! ### Soundness -/

private theorem settled_iff (c : Certificate) (w t : ℕ) :
    settled c w t = true ↔ ∀ d ∈ c, d.1 = w → d.2.1 < t := by
  simp only [settled, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  exact forall₂_congr fun d _ => by tauto

private theorem edgeCond_iff (c : Certificate) (v t u : ℕ) (e : ℕ × ℕ) :
    edgeCond c v t u e = true ↔ (e.1 = u → e.2 ≠ v → settled c e.2 t = true) ∧
      (e.2 = u → e.1 ≠ v → settled c e.1 t = true) := by
  simp only [edgeCond, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq]
  tauto

/-- **Soundness.** A passing certificate gives a well-formed instance with a zero forcing set of at
most `K` vertices: the vertices below `n` that have no triple. -/
private theorem check_sound {i : ℕ × List (ℕ × ℕ) × ℕ} {c : Certificate}
    (h : check i c = true) : edgesOk i.1 i.2.1 = true ∧ ZeroForcingNumberFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hwf, hent⟩, hnd⟩, hcount⟩ := h
  refine ⟨hwf, ?_⟩
  simp only [edgesOk, decide_eq_true_eq] at hwf
  have hedge (d : ℕ × ℕ × ℕ) (hd : d ∈ c) :
      d.2.2 < n ∧ d.1 < n ∧ d.2.2 ≠ d.1 ∧ ((d.2.2, d.1) ∈ E ∨ (d.1, d.2.2) ∈ E) := by
    have he : (d.2.2, d.1) ∈ E ∨ (d.1, d.2.2) ∈ E := of_decide_eq_true (by
      have := hent d hd
      simp only [entryOk, Bool.and_eq_true] at this
      exact this.1.1)
    rcases he with he | he
    · obtain ⟨h₁, h₂, h₃, -⟩ := hwf.2 _ he
      exact ⟨h₁, h₂, h₃, Or.inl he⟩
    · obtain ⟨h₁, h₂, h₃, -⟩ := hwf.2 _ he
      exact ⟨h₂, h₁, Ne.symm h₃, Or.inr he⟩
  let V := c.map Prod.fst
  let S : Finset (Fin n) := Finset.univ.filter fun x => (x : ℕ) ∉ V
  let G := SimpleGraph.fromRel fun a b : Fin n => ((a : ℕ), (b : ℕ)) ∈ E
  refine ⟨S, ?_, ?_⟩
  · -- `S` has `n - |c|` vertices.
    have hV : (Finset.univ.filter fun x : Fin n => (x : ℕ) ∈ V).card = c.length := by
      have hmap : (Finset.univ.filter fun x : Fin n => (x : ℕ) ∈ V).map Fin.valEmbedding =
          V.toFinset := by
        ext y
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, List.mem_toFinset]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro hy
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
          exact ⟨⟨d.1, (hedge d hd).2.1⟩, hy, rfl⟩
      rw [← Finset.card_map, hmap, List.toFinset_card_of_nodup hnd, List.length_map]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun x : Fin n => (x : ℕ) ∈ V)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    change (Finset.univ.filter fun x : Fin n => ¬(x : ℕ) ∈ V).card ≤ K
    omega
  · -- Every vertex is forced, by strong induction on the stages of the triples.
    have key : ∀ t (x : Fin n), (∀ d ∈ c, d.1 = (x : ℕ) → d.2.1 < t) →
        Forced G S x := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro x hx
        by_cases hS : x ∈ S
        · exact Forced.init hS
        · have hxV : (x : ℕ) ∈ V := by simpa [S] using hS
          obtain ⟨d, hd, hdx⟩ := List.mem_map.mp hxV
          obtain ⟨hu, -, huv, hE⟩ := hedge d hd
          have hok' := hent d hd
          simp only [entryOk, Bool.and_eq_true, List.all_eq_true] at hok'
          obtain ⟨⟨-, hsu⟩, hall⟩ := hok'
          have htd := hx d hd hdx
          let u : Fin n := ⟨d.2.2, hu⟩
          have hadj : G.Adj u x := by
            rw [SimpleGraph.fromRel_adj]
            refine ⟨fun h => huv ((congrArg Fin.val h).trans hdx.symm), ?_⟩
            rw [← hdx]
            exact hE
          refine Forced.force (ih _ htd u fun d' hd' h' => (settled_iff c _ _).mp hsu d' hd' h')
            hadj fun w hw hwx => ih _ htd w fun d' hd' h' => ?_
          rw [SimpleGraph.fromRel_adj] at hw
          obtain ⟨huw, hw | hw⟩ := hw
          · have hc := (edgeCond_iff c _ _ _ _).mp (hall _ hw)
            refine (settled_iff c _ _).mp (hc.1 rfl fun h => hwx ?_) d' hd' h'
            exact Fin.ext (h.trans hdx)
          · have hc := (edgeCond_iff c _ _ _ _).mp (hall _ hw)
            refine (settled_iff c _ _).mp (hc.2 rfl fun h => hwx ?_) d' hd' h'
            exact Fin.ext (h.trans hdx)
    intro x
    exact key ((c.map fun d => d.2.1).sum + 1) x fun d hd _ =>
      Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem hd))

/-! ### Completeness -/

/-- The vertices that are black after `k` rounds of forcing started from `S`. -/
private def Stage {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ → Fin n → Prop
  | 0, v => v ∈ S
  | k + 1, v => Stage G S k v ∨
      ∃ u, Stage G S k u ∧ G.Adj u v ∧ ∀ w, G.Adj u w → w ≠ v → Stage G S k w

private theorem Stage.mono {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {k : ℕ}
    {v : Fin n} (h : Stage G S k v) : ∀ j, Stage G S (k + j) v
  | 0 => h
  | j + 1 => Or.inl (Stage.mono h j)

private theorem Stage.mono_le {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {k k' : ℕ}
    {v : Fin n} (h : Stage G S k v) (hk : k ≤ k') : Stage G S k' v := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact Stage.mono h j

/-- A forced vertex is black after finitely many rounds. -/
private theorem exists_stage {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {v : Fin n}
    (h : Forced G S v) : ∃ k, Stage G S k v := by
  classical
  induction h with
  | init hv => exact ⟨0, hv⟩
  | @force u v _ hadj _ ihu ihw =>
    obtain ⟨a, ha⟩ := ihu
    let b : Fin n → ℕ := fun w =>
      if hw : G.Adj u w ∧ w ≠ v then Classical.choose (ihw w hw.1 hw.2) else 0
    refine ⟨a + Finset.univ.sum b + 1, Or.inr ⟨u, ha.mono_le (by omega), hadj, fun w hw hwv => ?_⟩⟩
    have hb : b w = Classical.choose (ihw w hw hwv) := by simp [b, hw, hwv]
    have hspec := Classical.choose_spec (ihw w hw hwv)
    rw [← hb] at hspec
    refine hspec.mono_le ?_
    have : b w ≤ Finset.univ.sum b :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
    omega

/-- The triples `(x, r x, f x)` of the vertices `x` of a list `L`, for a rank `r` and a forcer
`f`. -/
private def certificateOf {n : ℕ} (L : List (Fin n)) (r : Fin n → ℕ) (f : Fin n → Fin n) :
    Certificate :=
  L.map fun x : Fin n => ((x : ℕ), r x, (f x : ℕ))

/-- **Completeness.** A well-formed instance with a zero forcing set of at most `K` vertices
passes a certificate with at most `2 |E|` triples, whose vertices are below `n` and whose stages
are at most `2 |E|`. -/
private theorem check_complete {i : ℕ × List (ℕ × ℕ) × ℕ} (hok : edgesOk i.1 i.2.1 = true)
    (hf : ZeroForcingNumberFeasible i) :
    ∃ c : Certificate, check i c = true ∧ c.length ≤ 2 * i.2.1.length ∧
      ∀ d ∈ c, d.1 < i.1 ∧ d.2.1 < 2 * i.2.1.length + 1 ∧ d.2.2 < i.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨S, hcard, hforced⟩ := hf
  dsimp only at hcard ⊢
  have hw := of_decide_eq_true hok
  let G := SimpleGraph.fromRel fun a b : Fin n => ((a : ℕ), (b : ℕ)) ∈ E
  have hreach (x : Fin n) : ∃ k, Stage G S k x := exists_stage (hforced x)
  let k : Fin n → ℕ := fun x => Nat.find (hreach x)
  -- A vertex outside `S` has a forcer at the round before its own.
  have hforcer (x : Fin n) : ∃ u, x ∉ S → (Stage G S (k x - 1) u ∧ G.Adj u x ∧
      ∀ w, G.Adj u w → w ≠ x → Stage G S (k x - 1) w) := by
    by_cases hx : x ∈ S
    · exact ⟨x, fun h => absurd hx h⟩
    · have hk := Nat.find_spec (hreach x)
      have hk0 : k x ≠ 0 := by
        intro h0
        have : Stage G S 0 x := h0 ▸ hk
        exact hx this
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hmin : ¬Stage G S j x := Nat.find_min (hreach x) (by
        change j < k x
        omega)
      have hk' : Stage G S (j + 1) x := by
        have : k x = j + 1 := hj
        rw [← this]
        exact hk
      rcases hk' with h | ⟨u, hu, hadj, hw'⟩
      · exact absurd h hmin
      · refine ⟨u, fun _ => ?_⟩
        have : k x - 1 = j := by omega
        rw [this]
        exact ⟨hu, hadj, hw'⟩
  choose f hfspec using hforcer
  -- A vertex that is black after round `j` and lies outside `S` was reached by round `j`.
  have hk_le (y : Fin n) (j : ℕ) (hy : Stage G S j y) : k y ≤ j := Nat.find_le hy
  let T : Finset (Fin n) := Finset.univ.filter fun x => x ∉ S
  let r : Fin n → ℕ := fun x => (T.filter fun z => k z < k x).card
  have hr_lt (y x : Fin n) (hy : y ∉ S) (hyx : k y < k x) : r y < r x := by
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset fun z hz => ?_).mpr ⟨y, ?_, ?_⟩
    · simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hyx⟩
    · simp [T, hy, hyx]
    · simp
  have hk_pos (x : Fin n) (hx : x ∉ S) : 0 < k x := by
    refine Nat.pos_of_ne_zero fun h0 => hx ?_
    have hk := Nat.find_spec (hreach x)
    have : Stage G S 0 x := by
      have h0' : Nat.find (hreach x) = 0 := h0
      rw [h0'] at hk
      exact hk
    exact this
  -- A vertex reached in the round before that of `x` has a smaller rank than `x`.
  have hbefore (x y : Fin n) (hx : x ∉ S) (hy : y ∉ S) (h : Stage G S (k x - 1) y) : r y < r x :=
    hr_lt y x hy (by have := hk_le y _ h; have := hk_pos x hx; omega)
  let L := T.toList
  have hL (x : Fin n) : x ∈ L ↔ x ∉ S := by simp [L, T]
  have hLnd : L.Nodup := Finset.nodup_toList T
  have hT : T.card + S.card = n := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun x : Fin n => x ∈ S)
    have hS : (Finset.univ.filter fun x : Fin n => x ∈ S) = S := by ext; simp
    rw [hS, Finset.card_univ, Fintype.card_fin] at hsum
    change S.card + T.card = n at hsum
    omega
  -- Every vertex outside `S` is an endpoint of an edge.
  have hend (x : Fin n) (hx : x ∉ S) : (x : ℕ) ∈ E.flatMap fun e => [e.1, e.2] := by
    obtain ⟨-, hadj, -⟩ := hfspec x hx
    obtain ⟨-, he | he⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hadj
    · exact List.mem_flatMap.mpr ⟨_, he, by simp⟩
    · exact List.mem_flatMap.mpr ⟨_, he, by simp⟩
  have hTlen : T.card ≤ 2 * E.length := by
    have hsub : (L.map Fin.val).Subperm (E.flatMap fun e => [e.1, e.2]) := by
      refine (hLnd.map Fin.val_injective).subperm fun v hv => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact hend x ((hL x).mp hx)
    have h₁ := hsub.length_le
    have h₂ : (E.flatMap fun e => [e.1, e.2]).length = 2 * E.length := by
      simp [List.length_flatMap, mul_comm]
    rw [List.length_map, Finset.length_toList] at h₁
    omega
  have hmem (d : ℕ × ℕ × ℕ) (hd : d ∈ certificateOf L r f) :
      ∃ x ∈ L, d = ((x : ℕ), r x, (f x : ℕ)) := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    exact ⟨x, hx, rfl⟩
  -- The triples of a vertex `y` outside `S` that is reached before `x` have a smaller stage.
  have hsettled (x y : Fin n) (hx : x ∉ S) (h : Stage G S (k x - 1) y) :
      settled (certificateOf L r f) y (r x) = true := by
    rw [settled_iff]
    intro d hd hdy
    obtain ⟨z, hz, rfl⟩ := hmem d hd
    have hzy : z = y := Fin.ext hdy
    subst hzy
    exact hbefore x z hx ((hL z).mp hz) h
  refine ⟨certificateOf L r f, ?_, ?_, fun d hd => ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨hok, fun d hd => ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hmem d hd
      have hxS := (hL x).mp hx
      obtain ⟨hfu, hadj, hfw⟩ := hfspec x hxS
      simp only [entryOk, Bool.and_eq_true, List.all_eq_true]
      refine ⟨⟨?_, hsettled x (f x) hxS hfu⟩, fun e he => (edgeCond_iff _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
      · obtain ⟨-, h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hadj
        exact decide_eq_true h
      · intro he1 he2
        have hlt := (hw.2 e he).2.1
        refine hsettled x ⟨e.2, hlt⟩ hxS (hfw _ ?_ fun h => he2 (congrArg Fin.val h))
        rw [SimpleGraph.fromRel_adj]
        refine ⟨fun h => (hw.2 e he).2.2.1 ?_, Or.inl ?_⟩
        · rw [he1]
          exact congrArg Fin.val h
        · rw [← he1]
          exact he
      · intro he1 he2
        have hlt := (hw.2 e he).1
        refine hsettled x ⟨e.1, hlt⟩ hxS (hfw _ ?_ fun h => he2 (congrArg Fin.val h))
        rw [SimpleGraph.fromRel_adj]
        refine ⟨fun h => (hw.2 e he).2.2.1 ?_, Or.inr ?_⟩
        · rw [he1]
          exact (congrArg Fin.val h).symm
        · rw [← he1]
          exact he
    · simp only [certificateOf, List.map_map, Function.comp_def]
      exact hLnd.map Fin.val_injective
    · simp only [certificateOf, List.length_map, L, Finset.length_toList]
      omega
  · simp only [certificateOf, List.length_map, L, Finset.length_toList]
    exact hTlen
  · obtain ⟨x, -, rfl⟩ := hmem d hd
    refine ⟨x.isLt, ?_, (f x).isLt⟩
    have : r x ≤ T.card := Finset.card_filter_le _ _
    change r x < _
    omega

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le

/-- **ZERO FORCING NUMBER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem zeroForcingNumber_mem_NP :
    zeroForcingNumberDec ∈ Cslib.Complexity.NP := by
  classical
  have hpair := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hdec := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hpair)
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hdec)
      polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat hpair))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat hdec))
    (P := fun i => edgesOk i.1 i.2.1 = true ∧ ZeroForcingNumberFeasible i) ?_
    (V := fun z => check z.1 z.2) ?_ (fun _ _ => check_sound)
    (Polynomial.X * (Polynomial.C 4 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ) x with
    | none => simp [zeroForcingNumberDec, hx]
    | some i =>
      simp only [zeroForcingNumberDec, hx, Option.some.injEq, exists_eq_left', edgesOk,
        decide_eq_true_eq]
      rfl
  · unfold check edgesOk entryOk edgeIn edgeCond settled
    simp only [← List.dedup_eq_self, Bool.decide_and, List.decide_forall_mem, Bool.decide_or,
      ne_eq, decide_not]
    fun_prop
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, hc, hlen, hb⟩ := check_complete hw hf
    refine ⟨c, hc, ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_one]
    have hE := length_le_length_bitEncode i.2.1
    -- Each triple from `check_complete` encodes in at most twice the canonical input length.
    refine (length_bitEncode_list_le (m := 2 * (bitEncode i).length) ?_).trans ?_
    · intro d hd
      obtain ⟨hv, ht, hu⟩ := hb d hd
      have := Nat.size_le_size hv.le
      have := Nat.size_le_size hu.le
      have := size_le_self d.2.1
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    · refine Nat.mul_le_mul ?_ (by omega)
      simp only [length_bitEncode_prod]
      omega

end MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber

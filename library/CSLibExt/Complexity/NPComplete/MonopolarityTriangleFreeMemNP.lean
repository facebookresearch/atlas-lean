/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MonopolarityTriangleFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MONOPOLARITY OF TRIANGLE-FREE GRAPHS belongs to NP

This module proves `monopolarityTriangleFree_mem_NP`, showing that `monopolarityTriangleFreeDec`
belongs to `Cslib.Complexity.NP` (derived here).

## References

* [R. Churchley and J. Huang, *On the Polarity and Monopolarity of Graphs*][churchley2014polarity]
  (not read; unverified), credited for the problem only.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFree

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded certificates -/

-- The certificate is a pair `(C, S)` of a GRAPH COLORING certificate `C` and a list `S` of
-- vertices.
private abbrev Cert := List (ℕ × ℕ) × List ℕ

private def inS (S : List ℕ) (v : ℕ) : Bool := S.any fun u => decide (v = u)

private def adj (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  E.any fun f => decide (f.1 = a) && decide (f.2 = b) || decide (f.1 = b) && decide (f.2 = a)

-- For arcs `x → y` and `y' → z`: when they meet (`y = y'`), the three vertices are not all in
-- `S` with `x ≠ z`, and `x` is not adjacent to `z`.
private def pairOk (E : List (ℕ × ℕ)) (S : List ℕ) (x y y' z : ℕ) : Bool :=
  !(decide (y = y') && !decide (x = z) && inS S x && inS S y && inS S z) &&
    !(decide (y = y') && adj E x z)

private def pairAll (E : List (ℕ × ℕ)) (S : List ℕ) (e f : ℕ × ℕ) : Bool :=
  pairOk E S e.1 e.2 f.1 f.2 && pairOk E S e.1 e.2 f.2 f.1 &&
    pairOk E S e.2 e.1 f.1 f.2 && pairOk E S e.2 e.1 f.2 f.1

private def check (i : MonopolarityTriangleFreeInstance) (c : Cert) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2 c.1 &&
    i.2.all (fun e => inS c.2 e.1 || inS c.2 e.2) &&
    i.2.all fun e => i.2.all (pairAll i.2 c.2 e)

private theorem inS_iff {S : List ℕ} {v : ℕ} : inS S v = true ↔ v ∈ S := by
  simp [inS]

private theorem adj_iff {E : List (ℕ × ℕ)} {a b : ℕ} :
    adj E a b = true ↔ (a, b) ∈ E ∨ (b, a) ∈ E := by
  simp only [adj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨f, hf, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · exact .inl (by rw [← h₁, ← h₂]; exact hf)
    · exact .inr (by rw [← h₁, ← h₂]; exact hf)
  · rintro (h | h)
    · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩

private theorem pairOk_iff {E : List (ℕ × ℕ)} {S : List ℕ} {x y z : ℕ} :
    pairOk E S x y y z = true ↔
      ¬(x ≠ z ∧ x ∈ S ∧ y ∈ S ∧ z ∈ S) ∧ ¬((x, z) ∈ E ∨ (z, x) ∈ E) := by
  unfold pairOk
  rw [← adj_iff, ← inS_iff, ← inS_iff, ← inS_iff]
  generalize adj E x z = a
  generalize inS S x = p
  generalize inS S y = q
  generalize inS S z = r
  cases a <;> cases p <;> cases q <;> cases r <;> by_cases h : x = z <;> simp [h]

-- The graph's adjacency in terms of the edge list.
private theorem graph_adj {i : MonopolarityTriangleFreeInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ i.2 ∨ (v.val, u.val) ∈ i.2) :=
  Iff.rfl

-- Two arcs of the graph meeting at `y` pass `pairAll` in one of its four orientations.
private theorem pairOk_of_adj {i : MonopolarityTriangleFreeInstance} {S : List ℕ}
    (h : ∀ e ∈ i.2, ∀ f ∈ i.2, pairAll i.2 S e f = true) {x y z : Fin i.1}
    (hxy : (Graph i).Adj x y) (hyz : (Graph i).Adj y z) :
    pairOk i.2 S x.val y.val y.val z.val = true := by
  rcases hxy.2 with he | he <;> rcases hyz.2 with hf | hf <;>
    have hp := h _ he _ hf <;> simp only [pairAll, Bool.and_eq_true] at hp
  · exact hp.1.1.1
  · exact hp.1.1.2
  · exact hp.1.2
  · exact hp.2

/-! ### Soundness -/

private theorem sound {i : MonopolarityTriangleFreeInstance} {c : Cert} (h : check i c = true) :
    WellFormed i ∧ MonopolarityTriangleFreeFeasible i := by
  classical
  obtain ⟨n, E⟩ := i
  obtain ⟨C, S⟩ := c
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hC, hcov⟩, hpair⟩ := h
  have hwf := (GraphColoring.Verification.sound hC).1
  have pok := fun {x y z} hxy hyz => pairOk_iff.mp (pairOk_of_adj (i := (n, E)) hpair
    (x := x) (y := y) (z := z) hxy hyz)
  refine ⟨⟨hwf, fun s hs => ?_⟩, ?_⟩
  · obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact (pok hab hbc).2 hac.2
  · refine ⟨{v | v.val ∉ S}, fun u hu v hv _ huv => ?_, ?_⟩
    · rcases huv.2 with he | he
      · rcases (Bool.or_eq_true _ _).mp (hcov _ he) with h | h
        · exact hu (inS_iff.mp h)
        · exact hv (inS_iff.mp h)
      · rcases (Bool.or_eq_true _ _).mp (hcov _ he) with h | h
        · exact hv (inS_iff.mp h)
        · exact hu (inS_iff.mp h)
    · -- In the induced graph on `S`, a vertex reaches only itself and its neighbours.
      have key : ∀ (u v : ↥({v : Fin n | v.val ∉ S}ᶜ)),
          ((Graph (n, E)).induce {v | v.val ∉ S}ᶜ).Reachable u v →
            u = v ∨ ((Graph (n, E)).induce {v | v.val ∉ S}ᶜ).Adj u v := by
        intro u v ⟨p⟩
        induction p with
        | nil => exact .inl rfl
        | @cons a w b hadj q ih =>
          rcases ih with rfl | hwb
          · exact .inr hadj
          · by_cases hab : a = b
            · exact .inl hab
            · exfalso
              have ha : a.val.val ∈ S := not_not.mp a.2
              have hw : w.val.val ∈ S := not_not.mp w.2
              have hb : b.val.val ∈ S := not_not.mp b.2
              exact (pok hadj hwb).1
                ⟨fun h => hab (Subtype.ext (Fin.ext h)), ha, hw, hb⟩
      intro u v huv hr
      exact (key u v hr).resolve_left huv

/-! ### Completeness -/

private theorem complete {i : MonopolarityTriangleFreeInstance} (hw : WellFormed i)
    (hf : MonopolarityTriangleFreeFeasible i) :
    ∃ c : Cert, check i c = true ∧ c.1.length = i.2.length ∧
      (∀ y ∈ c.1, y.1 < 2 * i.2.length ∧ y.2 < 2 * i.2.length) ∧
      c.2.length ≤ 2 * i.2.length ∧ ∀ v ∈ c.2, v < i.1 := by
  classical
  obtain ⟨n, E⟩ := i
  obtain ⟨hbw, htf⟩ := hw
  obtain ⟨A, hA, hcl⟩ := hf
  have hgc : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible] using
      (GraphColoring.Graph (n, E, n)).colorable_of_fintype
  obtain ⟨C, hC, hClen, hCb⟩ := GraphColoring.Verification.complete (K := n) hbw hgc
  let out (v : ℕ) : Prop := ∃ h : v < n, (⟨v, h⟩ : Fin n) ∉ A
  let S := (E.flatMap fun e => [e.1, e.2]).filter fun v => decide (out v)
  have memS {v : ℕ} (hv : ∃ e ∈ E, e.1 = v ∨ e.2 = v) : v ∈ S ↔ out v := by
    obtain ⟨e, he, hev⟩ := hv
    simp only [S, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨⟨e, he, hev.imp Eq.symm Eq.symm⟩, h⟩⟩
  -- Membership in `S` for the endpoints of an arc of the graph.
  have memS' {u : Fin n} {w : Fin n} (h : (Graph (n, E)).Adj u w) : u.val ∈ S ↔ u ∉ A := by
    rw [memS]
    · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨u.isLt, h⟩⟩
    · rcases h.2 with he | he
      · exact ⟨_, he, .inl rfl⟩
      · exact ⟨_, he, .inr rfl⟩
  refine ⟨(C, S), ?_, hClen, hCb, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨hC, fun e he => ?_⟩, fun e he f hf => ?_⟩
    · obtain ⟨hu, hv, hne, -⟩ := hbw.2 e he
      let u : Fin n := ⟨e.1, hu⟩
      let v : Fin n := ⟨e.2, hv⟩
      have hadj : (Graph (n, E)).Adj u v := ⟨fun h => hne (congrArg Fin.val h), .inl he⟩
      rw [Bool.or_eq_true, inS_iff, inS_iff]
      by_contra hno
      simp only [not_or] at hno
      exact hA (not_not.mp fun h => hno.1 ((memS' hadj).mpr h))
        (not_not.mp fun h => hno.2 ((memS' hadj.symm).mpr h)) hadj.ne hadj
    · -- Every arc of `e` and of `f` passes; arcs that do not meet pass trivially.
      have arc : ∀ x y : ℕ, ((x, y) = e ∨ (y, x) = e) → ∃ a b : Fin n,
          a.val = x ∧ b.val = y ∧ (Graph (n, E)).Adj a b := by
        rintro x y (rfl | rfl)
        · obtain ⟨hu, hv, hne, -⟩ := hbw.2 _ he
          exact ⟨⟨x, hu⟩, ⟨y, hv⟩, rfl, rfl, fun h => hne (congrArg Fin.val h), .inl he⟩
        · obtain ⟨hu, hv, hne, -⟩ := hbw.2 _ he
          exact ⟨⟨x, hv⟩, ⟨y, hu⟩, rfl, rfl, fun h => hne (congrArg Fin.val h).symm, .inr he⟩
      have arc' : ∀ x y : ℕ, ((x, y) = f ∨ (y, x) = f) → ∃ a b : Fin n,
          a.val = x ∧ b.val = y ∧ (Graph (n, E)).Adj a b := by
        rintro x y (rfl | rfl)
        · obtain ⟨hu, hv, hne, -⟩ := hbw.2 _ hf
          exact ⟨⟨x, hu⟩, ⟨y, hv⟩, rfl, rfl, fun h => hne (congrArg Fin.val h), .inl hf⟩
        · obtain ⟨hu, hv, hne, -⟩ := hbw.2 _ hf
          exact ⟨⟨x, hv⟩, ⟨y, hu⟩, rfl, rfl, fun h => hne (congrArg Fin.val h).symm, .inr hf⟩
      have good : ∀ x y y' z : ℕ, ((x, y) = e ∨ (y, x) = e) → ((y', z) = f ∨ (z, y') = f) →
          pairOk E S x y y' z = true := by
        intro x y y' z hxy hyz
        by_cases hyy : y = y'
        · rw [← hyy] at hyz ⊢
          obtain ⟨a, b, ha, hb, hab⟩ := arc x y hxy
          obtain ⟨b', c, hb', hc, hbc⟩ := arc' y z hyz
          rw [show b' = b from Fin.ext (hb'.trans hb.symm)] at hbc
          subst ha hb hc
          rw [pairOk_iff]
          have hac : ¬(Graph (n, E)).Adj a c := fun h => htf {a, b, c}
            (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, h, hbc⟩)
          refine ⟨fun ⟨hne, ha, hb, hc⟩ => hac ?_, fun h => hac ⟨?_, h⟩⟩
          · have hr : ((Graph (n, E)).induce Aᶜ).Reachable ⟨a, (memS' hab).mp ha⟩
                ⟨c, (memS' hbc.symm).mp hc⟩ :=
              (SimpleGraph.Adj.reachable (G := (Graph (n, E)).induce Aᶜ)
                (u := ⟨a, (memS' hab).mp ha⟩) (v := ⟨b, (memS' hbc).mp hb⟩) hab).trans
                (SimpleGraph.Adj.reachable (G := (Graph (n, E)).induce Aᶜ)
                  (u := ⟨b, (memS' hbc).mp hb⟩) (v := ⟨c, (memS' hbc.symm).mp hc⟩) hbc)
            exact hcl _ _ (fun h => hne (congrArg (fun w => w.val.val) h)) hr
          · intro hac'
            subst hac'
            rcases h with h | h
            · exact (hbw.2 _ h).2.2.1 rfl
            · exact (hbw.2 _ h).2.2.1 rfl
        · simp [pairOk, hyy]
      simp only [pairAll, Bool.and_eq_true]
      exact ⟨⟨⟨good _ _ _ _ (.inl rfl) (.inl rfl), good _ _ _ _ (.inl rfl) (.inr rfl)⟩,
        good _ _ _ _ (.inr rfl) (.inl rfl)⟩, good _ _ _ _ (.inr rfl) (.inr rfl)⟩
  · calc S.length ≤ (E.flatMap fun e => [e.1, e.2]).length := List.length_filter_le _ _
      _ = 2 * E.length := by
        clear hbw htf hC hClen hCb memS memS'
        induction E with
        | nil => rfl
        | cons e E ih => simp only [List.flatMap_cons, List.length_append]; simp; omega
  · intro v hv
    simp only [S, List.mem_filter, decide_eq_true_eq] at hv
    exact hv.2.1

/-! ### The check is polynomial-time -/

-- The colouring part of `check` is the GRAPH COLORING check on the instance `(n, E, n)`.
private theorem polyCheck :
    PolyRaw fun z : MonopolarityTriangleFreeInstance × Cert => check z.1 z.2 := by
  have hok : PolyRaw fun z : MonopolarityTriangleFreeInstance × Cert =>
      GraphColoring.Verification.ok z.1.1 z.1.1 z.1.2 z.2.1 := by
    have f := polyFirstFrame
    have a := polyAfterFrame
    refine ⟨_, polyBit ((StreamScan.polyPair (polyPack (f.comp f) (polyPack (f.comp a) (f.comp f)))
      (a.comp f)).comp GraphColoring.Verification.isPolyTime_gcCheck), fun ⟨⟨n, E⟩, C, S⟩ => ?_⟩
    simp only [Function.comp_apply, PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit]
    change [GraphColoring.Verification.gcCheck (bitEncode (n, E, n)) (bitEncode C)] = _
    simp only [GraphColoring.Verification.gcCheck, bitDecode_bitEncode, PolyRaw.encode_bool]
  refine (hok.and_comp ?_).and_comp ?_
  · unfold inS
    fun_prop
  · unfold pairAll pairOk adj inS
    fun_prop

/-! ### The theorem -/

/-- **MONOPOLARITY OF TRIANGLE-FREE GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem monopolarityTriangleFree_mem_NP :
    monopolarityTriangleFreeDec ∈ Cslib.Complexity.NP := by
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (polyCanonical_prod polyCanonical_nat (polyCanonical_list cp))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list dp))
    (polyCanonical_prod (polyCanonical_list cp) (polyCanonical_list polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list dp) (polyDecodable_list polyDecodable_nat))
    (P := fun i => WellFormed i ∧ MonopolarityTriangleFreeFeasible i) (fun x => ?_) polyCheck
    (fun _ _ => sound) (Polynomial.C 40 * (Polynomial.X + 1) ^ 2) ?_
  · unfold monopolarityTriangleFreeDec
    cases bitDecode (α := MonopolarityTriangleFreeInstance) x <;> simp
  · rintro ⟨n, E⟩ ⟨hw, hf⟩
    obtain ⟨⟨C, S⟩, hc, hC, hCb, hS, hSb⟩ := complete hw hf
    refine ⟨(C, S), hc, ?_⟩
    have h₁ := GraphColoring.Verification.witness_length_le C _ hCb
    have h₂ := list_nat_encode_length_le S n.size fun v hv => Nat.size_le_size (hSb v hv).le
    have h₃ := Nat.mul_le_mul_right (2 * n.size + 1) hS
    have h₄ := PolyRaw.length_le_encode_list E
    rw [hC] at h₁
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    nlinarith

end MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFree

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SpiralGalaxiesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.SpiralGalaxies.Board
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# SPIRAL GALAXIES belongs to NP

The certificate lists the cells of the board, each with the centre of its galaxy and a level. The
first cell whose square contains the centre is the root of the galaxy, and every other cell must
have a side-adjacent cell of the same galaxy with a smaller level, which certifies that the
galaxies are connected. In the other direction, the distances to the roots inside the galaxies are
levels bounded by the number of cells.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le size_le_self)

/-- An entry of a certificate: a cell, the centre of its galaxy and its level. -/
private abbrev Entry := (ℕ × ℕ) × (ℕ × ℕ) × ℕ

/-- The conditions on a certificate `L` for the puzzle `i`. -/
private def Valid (i : SpiralGalaxiesInstance) (L : List Entry) : Prop :=
  WellFormed i ∧
  (∀ r ∈ List.range (rows i), ∀ c ∈ List.range (cols i), ∃ e ∈ L, e.1.1 = r ∧ e.1.2 = c) ∧
  ∀ e ∈ L, (e.1.1 < rows i ∧ e.1.2 < cols i) ∧
    (∃ k ∈ centres i, e.2.1.1 = k.1 ∧ e.2.1.2 = k.2) ∧
    (∃ f ∈ L, f.1.1 + e.1.1 + 1 = e.2.1.1 ∧ f.1.2 + e.1.2 + 1 = e.2.1.2 ∧
      f.2.1.1 = e.2.1.1 ∧ f.2.1.2 = e.2.1.2) ∧
    ((e.1.1 = (e.2.1.1 - 1) / 2 ∧ e.1.2 = (e.2.1.2 - 1) / 2) ∨
      ∃ f ∈ L, ((e.1.1 = f.1.1 ∧ (e.1.2 + 1 = f.1.2 ∨ f.1.2 + 1 = e.1.2)) ∨
        (e.1.2 = f.1.2 ∧ (e.1.1 + 1 = f.1.1 ∨ f.1.1 + 1 = e.1.1))) ∧
          (f.2.1.1 = e.2.1.1 ∧ f.2.1.2 = e.2.1.2) ∧ f.2.2 < e.2.2) ∧
    (∀ f ∈ L, ¬ (f.1.1 = e.1.1 ∧ f.1.2 = e.1.2) ∨
      ((f.2.1.1 = e.2.1.1 ∧ f.2.1.2 = e.2.1.2) ∧ f.2.2 = e.2.2)) ∧
    ∀ k ∈ centres i, ¬ ((2 * e.1.1 < k.1 + 1 ∧ k.1 < 2 * e.1.1 + 3) ∧
      2 * e.1.2 < k.2 + 1 ∧ k.2 < 2 * e.1.2 + 3) ∨ (e.2.1.1 = k.1 ∧ e.2.1.2 = k.2)

private theorem mem_centres {i : SpiralGalaxiesInstance} (hw : WellFormed i) {k : ℕ × ℕ} :
    k ∈ centres i ↔
      k.1 ≤ 2 * rows i ∧ k.2 ≤ 2 * cols i ∧ (i.getD k.1 []).getD k.2 false = true := by
  conv_lhs => rw [eq_board hw]
  exact mem_centres_board

/-- A puzzle with a valid certificate is well formed and has a solution. -/
private theorem sound {i : SpiralGalaxiesInstance} {L : List Entry} (h : Valid i L) :
    WellFormed i ∧ SpiralGalaxiesFeasible i := by
  obtain ⟨hw, hcover, hall⟩ := h
  have hR : 0 < rows i := by have := hw.2.1; unfold rows; omega
  have hC : 0 < cols i := by have := hw.2.2.2.1; unfold cols; omega
  have hex (r c : ℕ) (h : r < rows i ∧ c < cols i) : ∃ e ∈ L, e.1.1 = r ∧ e.1.2 = c :=
    hcover r (List.mem_range.2 h.1) c (List.mem_range.2 h.2)
  choose! E hE using hex
  -- the entries of a certificate are determined by their cells
  have hfun {f : Entry} (hf : f ∈ L) : (E f.1.1 f.1.2).2 = f.2 := by
    obtain ⟨hmem, h₁, h₂⟩ := hE f.1.1 f.1.2 (hall f hf).1
    obtain ⟨⟨h₃, h₄⟩, h₅⟩ := ((hall f hf).2.2.2.2.1 _ hmem).resolve_left fun h => h ⟨h₁, h₂⟩
    exact Prod.ext (Prod.ext h₃ h₄) h₅
  refine ⟨hw, ?_⟩
  have := feasible_of_owner (R := rows i) (C := cols i)
    (mark := fun a b => (i.getD a []).getD b false) hR hC (fun r c => (E r c).2.1)
    (fun r c => (E r c).2.2) (fun r c hr hc => ?_) (fun a b r c ha hb hm hr hc ht => ?_)
    (fun r c hr hc => ?_) (fun r c hr hc => ?_)
  · rwa [← eq_board hw] at this
  · obtain ⟨hmem, -⟩ := hE r c ⟨hr, hc⟩
    obtain ⟨k, hk, h₁, h₂⟩ := (hall _ hmem).2.1
    rw [show (E r c).2.1 = k from Prod.ext h₁ h₂]
    exact (mem_centres hw).1 hk
  · obtain ⟨hmem, h₁, h₂⟩ := hE r c ⟨hr, hc⟩
    unfold Touches at ht
    obtain ⟨h₃, h₄⟩ := ((hall _ hmem).2.2.2.2.2 (a, b)
      ((mem_centres hw).2 ⟨ha, hb, hm⟩)).resolve_left fun h => h ⟨⟨by omega, by omega⟩, by omega,
        by omega⟩
    exact Prod.ext h₃ h₄
  · obtain ⟨hmem, h₁, h₂⟩ := hE r c ⟨hr, hc⟩
    obtain ⟨f, hf, h₃, h₄, h₅, h₆⟩ := (hall _ hmem).2.2.1
    refine ⟨f.1.1, f.1.2, (hall f hf).1.1, (hall f hf).1.2, by omega, by omega, ?_⟩
    rw [hfun hf]
    exact Prod.ext h₅ h₆
  · obtain ⟨hmem, h₁, h₂⟩ := hE r c ⟨hr, hc⟩
    rcases (hall _ hmem).2.2.2.1 with h₃ | ⟨f, hf, h₃, ⟨h₄, h₅⟩, h₆⟩
    · exact .inl (by omega)
    · refine .inr ⟨f.1.1, f.1.2, (hall f hf).1.1, (hall f hf).1.2, by unfold Beside; omega, ?_, ?_⟩
      · rw [hfun hf]
        exact Prod.ext h₄ h₅
      · rw [hfun hf]
        exact h₆

/-- A solved puzzle has a valid certificate with one entry per cell and bounded numbers. -/
private theorem complete {i : SpiralGalaxiesInstance} (hw : WellFormed i)
    (h : SpiralGalaxiesFeasible i) :
    ∃ L, Valid i L ∧ L.length = rows i * cols i ∧ ∀ e ∈ L, (e.1.1 < rows i ∧ e.1.2 < cols i) ∧
      (e.2.1.1 ≤ 2 * rows i ∧ e.2.1.2 ≤ 2 * cols i) ∧ e.2.2 ≤ rows i * cols i := by
  classical
  obtain ⟨g, hg⟩ := h
  have hR : 0 < rows i := by have := hw.2.1; unfold rows; omega
  have hC : 0 < cols i := by have := hw.2.2.2.1; unfold cols; omega
  have hk (j) := (mem_centres hw).1 (List.get_mem (centres i) j)
  -- the root of a galaxy
  let root (j : Fin (centres i).length) : Fin (rows i) × Fin (cols i) :=
    (⟨(((centres i).get j).1 - 1) / 2, by have := (hk j).1; omega⟩,
      ⟨(((centres i).get j).2 - 1) / 2, by have := (hk j).2.1; omega⟩)
  have hroot (j) : g (root j) = j := by
    have h₁ := (hk j).1
    have h₂ := (hk j).2.1
    apply (hg j).1 <;> dsimp only [root] <;> omega
  let G (j) := (SimpleGraph.pathGraph (rows i) □ SimpleGraph.pathGraph (cols i)).induce
    {p | g p = j}
  -- the distance to the root inside the galaxy
  let d (j) (p : Fin (rows i) × Fin (cols i)) : ℕ :=
    if h : g p = j then (G j).dist ⟨root j, hroot j⟩ ⟨p, h⟩ else 0
  let E (p : Fin (rows i) × Fin (cols i)) : Entry :=
    ((p.1, p.2), (centres i).get (g p), d (g p) p)
  let L := (Finset.univ : Finset (Fin (rows i) × Fin (cols i))).toList.map E
  have hmem (p) : E p ∈ L := List.mem_map_of_mem (by simp)
  have hex (e : Entry) (he : e ∈ L) : ∃ p, E p = e := by
    obtain ⟨p, -, hp⟩ := List.mem_map.1 he
    exact ⟨p, hp⟩
  refine ⟨L, ⟨hw, fun r hr c hc => ⟨_, hmem (⟨r, List.mem_range.1 hr⟩, ⟨c, List.mem_range.1 hc⟩),
    rfl, rfl⟩, fun e he => ?_⟩, by simp [L], fun e he => ?_⟩
  · obtain ⟨p, rfl⟩ := hex e he
    refine ⟨⟨p.1.2, p.2.2⟩, ⟨_, List.get_mem _ _, rfl, rfl⟩, ?_, ?_, fun f hf => ?_,
      fun k hk' => ?_⟩
    · obtain ⟨q, hq, h₁, h₂⟩ := (hg (g p)).2.1 p rfl
      exact ⟨E q, hmem q, h₁, h₂, by dsimp only [E]; rw [hq], by dsimp only [E]; rw [hq]⟩
    · by_cases hp : p = root (g p)
      · refine .inl ⟨?_, ?_⟩
        · exact congrArg (fun q : Fin (rows i) × Fin (cols i) => (q.1 : ℕ)) hp
        · exact congrArg (fun q : Fin (rows i) × Fin (cols i) => (q.2 : ℕ)) hp
      · have hne : (⟨p, rfl⟩ : {q | g q = g p}) ≠ ⟨root (g p), hroot (g p)⟩ :=
          fun h => hp (congrArg Subtype.val h)
        obtain ⟨⟨q, hq⟩, hadj, hdist⟩ := SimpleGraph.exists_parent (hg (g p)).2.2 hne
        have hadj' := SimpleGraph.boxProd_adj.1 (SimpleGraph.comap_adj.1 hadj)
        rw [SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff, Fin.ext_iff]
          at hadj'
        have hq' : g q = g p := hq
        refine .inr ⟨E q, hmem q, ?_, ⟨by dsimp only [E]; rw [hq'], by dsimp only [E]; rw [hq']⟩,
          ?_⟩
        · change (((p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1) ∧ (p.2 : ℕ) = q.2) ∨
            (((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2) ∧ (p.1 : ℕ) = q.1) at hadj'
          dsimp only [E]
          omega
        · dsimp only [E]
          rw [hq']
          dsimp only [d]
          rw [dite_eq_left hq', dite_eq_left rfl]
          change _ + 1 = _ at hdist
          exact Nat.lt_of_succ_le hdist.le
    · obtain ⟨q, rfl⟩ := hex f hf
      by_cases hpq : q = p
      · subst hpq; exact .inr ⟨⟨rfl, rfl⟩, rfl⟩
      · exact .inl fun h => hpq (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    · obtain ⟨j, rfl⟩ := List.get_of_mem hk'
      by_cases ht : (2 * (p.1 : ℕ) < ((centres i).get j).1 + 1 ∧
          ((centres i).get j).1 < 2 * (p.1 : ℕ) + 3) ∧
          2 * (p.2 : ℕ) < ((centres i).get j).2 + 1 ∧ ((centres i).get j).2 < 2 * (p.2 : ℕ) + 3
      · have : g p = j := (hg j).1 p (by omega) (by omega) (by omega) (by omega)
        subst this
        exact .inr ⟨rfl, rfl⟩
      · exact .inl ht
  · obtain ⟨p, rfl⟩ := hex e he
    refine ⟨⟨p.1.2, p.2.2⟩, ⟨(hk _).1, (hk _).2.1⟩, ?_⟩
    dsimp only [E, d]
    rw [dite_eq_left rfl]
    obtain ⟨w, hw', hl⟩ := ((hg (g p)).2.2.preconnected ⟨root (g p), hroot (g p)⟩
      ⟨p, rfl⟩).exists_path_of_dist
    have hcard := Fintype.card_le_of_injective (fun z : {q | g q = g p} => z.val)
      Subtype.val_injective
    rw [← hl]
    exact hw'.length_lt.le.trans (by simpa using hcard)

/-! ### The verifier -/

private abbrev Input := SpiralGalaxiesInstance × List Entry

private theorem checkValid : Test (fun q : Input => Valid q.1 q.2) := by
  -- Normalize just the field passed to a raw map, not the whole certificate.
  have viaRaw {α β γ : Type} [ia : BitstringEncoding α] [ib : BitstringEncoding β]
      [ic : BitstringEncoding γ] {f : α → β} {g : β → γ} (hf : Readable f)
      (hc : PolyCanonical β) (hg : PolyRaw g) : Readable (fun x => g (f x)) := by
    obtain ⟨_, hF, h⟩ := hf
    obtain ⟨_, hC, c⟩ := hc
    obtain ⟨_, hG, e⟩ := hg
    exact ⟨_, (hF.comp hC).comp hG, fun s x hx => by
      simp only [Function.comp_apply, c _ _ (h s x hx), e, bitDecode_bitEncode]⟩
  have halfRange {α : Type} [inst : BitstringEncoding α] :
      PolyRaw (fun l : List α => List.range (l.length / 2)) := by
    refine PolyRaw.range (by fun_prop) Polynomial.X fun l => ?_
    rw [Polynomial.eval_X]
    exact (Nat.div_le_self _ _).trans (PolyRaw.length_le_encode_list l)
  have x := Readable.input (Γ := Input)
  have hi := x.fst
  have hL := x.snd
  have first := hi.get (.const 0) []
  have rowCode := polyCanonical_list polyCanonical_bool
  have boardCode := polyCanonical_list rowCode
  have hR := viaRaw hi boardCode halfRange
  have hC := viaRaw first rowCode halfRange
  have hr := viaRaw hi boardCode (show PolyRaw rows by unfold rows; fun_prop)
  have hc := viaRaw hi boardCode (show PolyRaw cols by unfold cols; fun_prop)
  have hK := viaRaw hi boardCode (show PolyRaw centres by unfold centres; fun_prop)
  unfold Valid
  apply Test.and
  · have odd (n : ℕ) : n % 2 = 1 ↔ n = n / 2 + n / 2 + 1 := by omega
    simp only [WellFormed, odd]
    apply Test.and (Test.eq hi.len ((hr.add hr).add (.const 1)))
    apply Test.and (Test.le (.const 3) hi.len)
    apply Test.and (Test.eq first.len ((hc.add hc).add (.const 1)))
    apply Test.and (Test.le (.const 3) first.len)
    exact Test.all hi (Test.eq Readable.input.snd.len first.len.lift)
  apply Test.and
  · apply Test.all hR
    apply Test.all hC.lift
    apply Test.ex hL.lift.lift
    exact (Test.eq Readable.input.snd.fst.fst Readable.input.fst.fst.snd).and
      (Test.eq Readable.input.snd.fst.snd Readable.input.fst.snd)
  apply Test.all hL
  have e := (Readable.input (Γ := Input × Entry)).snd
  have er := e.fst.fst
  have ec := e.fst.snd
  have ea := e.snd.fst.fst
  have eb := e.snd.fst.snd
  have k := (Readable.input (Γ := (Input × Entry) × (ℕ × ℕ))).snd
  apply Test.and ((Test.lt er hr.lift).and (Test.lt ec hc.lift))
  apply Test.and (Test.ex hK.lift ((Test.eq ea.lift k.fst).and (Test.eq eb.lift k.snd)))
  have f := (Readable.input (Γ := (Input × Entry) × Entry)).snd
  have fr := f.fst.fst
  have fc := f.fst.snd
  have same := (Test.eq f.snd.fst.fst ea.lift).and (Test.eq f.snd.fst.snd eb.lift)
  apply Test.and
  · apply Test.ex hL.lift
    exact (Test.eq ((fr.add er.lift).add (.const 1)) ea.lift).and
      ((Test.eq ((fc.add ec.lift).add (.const 1)) eb.lift).and same)
  apply Test.and
  · have half : PolyRaw (fun n : ℕ => (n - 1) / 2) := by fun_prop
    apply Test.or ((Test.eq er (viaRaw ea polyCanonical_nat half)).and
      (Test.eq ec (viaRaw eb polyCanonical_nat half)))
    apply Test.ex hL.lift
    have horizontal := (Test.eq er.lift fr).and ((Test.eq (ec.lift.add (.const 1)) fc).or
      (Test.eq (fc.add (.const 1)) ec.lift))
    have vertical := (Test.eq ec.lift fc).and ((Test.eq (er.lift.add (.const 1)) fr).or
      (Test.eq (fr.add (.const 1)) er.lift))
    exact (horizontal.or vertical).and (same.and (Test.lt f.snd.snd e.snd.snd.lift))
  apply Test.and
  · apply Test.all hL.lift
    exact ((Test.eq fr er.lift).and (Test.eq fc ec.lift)).not.or
      (same.and (Test.eq f.snd.snd e.snd.snd.lift))
  · apply Test.all hK.lift
    simp only [two_mul]
    have touch {a b : (Input × Entry) × (ℕ × ℕ) → ℕ} (ha : Readable a) (hb : Readable b) :=
      (Test.lt (ha.add ha) (hb.add (.const 1))).and (Test.lt hb ((ha.add ha).add (.const 3)))
    exact ((touch er.lift k.fst).and (touch ec.lift k.snd)).not.or
      ((Test.eq ea.lift k.fst).and (Test.eq eb.lift k.snd))

/-- The encoding of a certificate with one entry per cell and bounded numbers is short. -/
private theorem length_certificate_le {x : List Bool} {i : SpiralGalaxiesInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {L : List Entry}
    (hlen : L.length = rows i * cols i)
    (hb : ∀ e ∈ L, (e.1.1 < rows i ∧ e.1.2 < cols i) ∧
      (e.2.1.1 ≤ 2 * rows i ∧ e.2.1.2 ≤ 2 * cols i) ∧ e.2.2 ≤ rows i * cols i) :
    (bitEncode L).length ≤ x.length * (26 * x.length + 13) := by
  have hcells : (2 * rows i + 1) * (2 * cols i + 1) ≤ x.length := by
    have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hx
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hw
    rw [List.map_congr_left (g := fun _ => 2 * cols i + 1)
      (fun row hrow => by rw [h₅ row hrow]; unfold cols; omega)] at h
    rw [List.map_const', List.sum_replicate, smul_eq_mul] at h
    rwa [show 2 * rows i + 1 = i.length by unfold rows; omega]
  have hs {k : ℕ} (hk : k ≤ x.length) : (bitEncode k).length ≤ x.length := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (size_le_self k).trans hk
  have hentry : ∀ e ∈ L, (bitEncode e).length ≤ 13 * x.length + 6 := by
    intro e he
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hb e he
    have e₁ := hs (k := e.1.1) (by nlinarith)
    have e₂ := hs (k := e.1.2) (by nlinarith)
    have e₃ := hs (k := e.2.1.1) (by nlinarith)
    have e₄ := hs (k := e.2.1.2) (by nlinarith)
    have e₅ := hs (k := e.2.2) (by nlinarith)
    simp only [length_bitEncode_prod]
    omega
  exact (length_bitEncode_list_le hentry).trans (Nat.mul_le_mul (by nlinarith) (by omega))

/-- **SPIRAL GALAXIES belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time.

Source: derived here. -/
public theorem spiralGalaxies_mem_NP : spiralGalaxiesDec ∈ Cslib.Complexity.NP := by
  have hi := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have cert := polyDecodable_list
    (polyDecodable_prod pair (polyDecodable_prod pair polyDecodable_nat))
  refine DecodedInputTests.mem_NP_of_checks (check := Valid)
    (good := fun i => WellFormed i ∧ SpiralGalaxiesFeasible i) hi cert
    (Polynomial.X * (Polynomial.C 26 * Polynomial.X + Polynomial.C 13)) (fun x => ?_)
    checkValid (fun _ _ => sound) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := SpiralGalaxiesInstance) x <;> simp [spiralGalaxiesDec, hx]
  · obtain ⟨L, hv, hlen, hb⟩ := complete h.1 h.2
    exact ⟨L, hv, by simpa using length_certificate_le hx h.1 hlen hb⟩

end MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies

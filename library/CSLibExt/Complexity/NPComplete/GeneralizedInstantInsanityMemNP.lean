/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeneralizedInstantInsanityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# GENERALIZED INSTANT INSANITY belongs to NP

A certificate lists, for each cube in order, the four colors `(f, b, r, l)` that the cube shows
on the front, back, right and left sides of the column. The check `check i T` asks that the
instance is well formed, that the certificate has one entry per cube, that some placement of each
cube (a front-back axis, a different right-left axis, and which face of each faces front and
right) shows the colors of its entry, and that on each of the four sides the colors of the entries
are pairwise distinct. With `|Q| = |C|` cubes whose colors are below `|C|`, pairwise distinct
colors on a side are exactly the colors `0, …, |C| - 1`, each once.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  stacking, and the side colors of a stacking of a well-formed instance pass; that certificate
  has at most `14 (|x| + 1)²` bits on an encoding `x` (`length_certificateOf_le`).
* `checkPoly`: polynomial-time tests on decoded inputs check each cube against its entry.
  For each side, a projection over the canonicalized certificate gives a list of colors for
  the distinctness test `BanksWinner.nodupRaw`.
* `generalizedInstantInsanity_mem_NP`: GENERALIZED INSTANT INSANITY belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedInstantInsanity

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests (Checks mem_NP_of_checks)

/-! ### The check on decoded instances -/

/-- The certificate: for each cube, in order, the colors it shows on the front, back, right and
left sides. -/
private abbrev Certificate := List (ℕ × ℕ × ℕ × ℕ)

/-- The placements of a cube: a front-back axis, a different right-left axis, and which face of
each faces front and right. -/
private def orientations : List (Fin 3 × Fin 3 × Bool × Bool) :=
  (List.finRange 3 ×ˢ List.finRange 3 ×ˢ [false, true] ×ˢ [false, true]).filter
    fun o => o.1 != o.2.1

private theorem mem_orientations (o : Fin 3 × Fin 3 × Bool × Bool) :
    o ∈ orientations ↔ o.1 ≠ o.2.1 := by
  obtain ⟨a, b, s, t⟩ := o
  cases s <;> cases t <;> simp [orientations, List.mem_filter, List.mem_product]

/-- The cube `c`, placed with orientation `o`, shows the colors `e` on the front, back, right and
left sides. -/
private def shows (c : Cube) (o : Fin 3 × Fin 3 × Bool × Bool) (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (faceColor c o.1 o.2.2.1 = e.1) && decide (faceColor c o.1 (!o.2.2.1) = e.2.1) &&
    decide (faceColor c o.2.1 o.2.2.2 = e.2.2.1) &&
    decide (faceColor c o.2.1 (!o.2.2.2) = e.2.2.2)

/-- Some placement of the cube `c` shows the colors `e`. -/
private def cubeOk (c : Cube) (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  orientations.any fun o => shows c o e

/-- The six colors of the cube `c` are below `n`. -/
private def colorsOk (n : ℕ) (c : Cube) : Bool :=
  (List.finRange 3).all fun a => decide (faceColor c a false < n) && decide (faceColor c a true < n)

/-- The color of the entry `e` on the front, back, right or left side. -/
private def side (k : Fin 4) : ℕ × ℕ × ℕ × ℕ → ℕ :=
  ![fun e => e.1, fun e => e.2.1, fun e => e.2.2.1, fun e => e.2.2.2] k

/-- The check of a certificate against a decoded instance. -/
private def check (i : GeneralizedInstantInsanityInstance) (T : Certificate) : Bool :=
  decide (i.2.length = i.1) && i.2.all (colorsOk i.1) &&
    (decide (i.2.length = T.length) && (i.2.zip T).all fun p => cubeOk p.1 p.2) &&
    (List.finRange 4).all fun k => decide (T.map (side k)).Nodup

private theorem colorsOk_iff (n : ℕ) (c : Cube) : colorsOk n c = true ↔
    c.1.1 < n ∧ c.1.2 < n ∧ c.2.1.1 < n ∧ c.2.1.2 < n ∧ c.2.2.1 < n ∧ c.2.2.2 < n := by
  simp [colorsOk, Fin.forall_fin_succ, faceColor, oppositePair, and_assoc]

private theorem faceColor_lt {n : ℕ} {c : Cube} (h : colorsOk n c = true) (a : Fin 3)
    (s : Bool) : faceColor c a s < n := by
  simp only [colorsOk, List.all_eq_true, List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq,
    forall_const] at h
  cases s
  · exact (h a).1
  · exact (h a).2

/-- With `m = n` cubes and colors below `n`, distinct colors on a side are each color once. -/
private theorem exactlyOnce_of_injective {n m : ℕ} (hm : m = n) {f : Fin m → ℕ}
    (hlt : ∀ q, f q < n) (hinj : Function.Injective f) : ExactlyOnce n f := by
  subst hm
  have hg : Function.Injective fun q => (⟨f q, hlt q⟩ : Fin m) := fun q₁ q₂ h =>
    hinj (congrArg Fin.val h)
  intro col hcol
  obtain ⟨q, hq⟩ := Finite.injective_iff_surjective.mp hg ⟨col, hcol⟩
  have hq' : f q = col := congrArg Fin.val hq
  exact ⟨q, hq', fun q' h' => hinj (h'.trans hq'.symm)⟩

private theorem injective_of_exactlyOnce {n m : ℕ} {f : Fin m → ℕ} (hlt : ∀ q, f q < n)
    (h : ExactlyOnce n f) : Function.Injective f := by
  intro q₁ q₂ he
  obtain ⟨q, -, hu⟩ := h (f q₁) (hlt q₁)
  exact (hu q₁ rfl).trans (hu q₂ he.symm).symm

/-- **Soundness.** A passing certificate gives a well-formed instance with a stacking. -/
private theorem check_sound {i : GeneralizedInstantInsanityInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ GeneralizedInstantInsanityFeasible i := by
  classical
  obtain ⟨n, cubes⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const] at h
  obtain ⟨⟨⟨hlen, hcol⟩, hTlen, hzip⟩, hnd⟩ := h
  have hq : ∀ q : Fin cubes.length, cubeOk (cubes.get q) (T.get (q.cast hTlen)) = true := by
    intro q
    have hmem := List.getElem_mem (l := cubes.zip T) (n := q.1) (by simp [← hTlen])
    rw [List.getElem_zip] at hmem
    simpa using hzip _ hmem
  have ho : ∀ q : Fin cubes.length,
      ∃ o ∈ orientations, shows (cubes.get q) o (T.get (q.cast hTlen)) = true := fun q => by
    simpa only [cubeOk, List.any_eq_true] using hq q
  choose o hoMem hoShows using ho
  have hlt : ∀ (q : Fin cubes.length) a s, faceColor (cubes.get q) a s < n := fun q =>
    faceColor_lt (hcol _ (List.get_mem _ _))
  -- On each side, the colors of the entries are distinct, hence each color once.
  have hside : ∀ (k : Fin 4) (g : Fin cubes.length → ℕ),
      (∀ q, g q = side k (T.get (q.cast hTlen))) → (∀ q, g q < n) → ExactlyOnce n g := by
    intro k g hg hgn
    refine exactlyOnce_of_injective hlen hgn fun q₁ q₂ he => Fin.ext ?_
    rw [hg, hg] at he
    have h₁ : (T.map (side k))[q₁.1]'(by simp [← hTlen]) =
        (T.map (side k))[q₂.1]'(by simp [← hTlen]) := by
      simpa using he
    exact (hnd k).getElem_inj_iff.mp h₁
  refine ⟨⟨hlen, fun c hc => (colorsOk_iff n c).mp (hcol c hc)⟩,
    fun q => (o q).1, fun q => (o q).2.1, fun q => (o q).2.2.1, fun q => (o q).2.2.2,
    fun q => (mem_orientations _).mp (hoMem q), ?_, ?_, ?_, ?_⟩
  · refine hside 0 _ (fun q => ?_) (fun q => hlt q _ _)
    have := hoShows q
    simp only [shows, Bool.and_eq_true, decide_eq_true_eq] at this
    simpa [side] using this.1.1.1
  · refine hside 1 _ (fun q => ?_) (fun q => hlt q _ _)
    have := hoShows q
    simp only [shows, Bool.and_eq_true, decide_eq_true_eq] at this
    simpa [side] using this.1.1.2
  · refine hside 2 _ (fun q => ?_) (fun q => hlt q _ _)
    have := hoShows q
    simp only [shows, Bool.and_eq_true, decide_eq_true_eq] at this
    simpa [side] using this.1.2
  · refine hside 3 _ (fun q => ?_) (fun q => hlt q _ _)
    have := hoShows q
    simp only [shows, Bool.and_eq_true, decide_eq_true_eq] at this
    simpa [side] using this.2

/-- The certificate of a stacking: the colors each cube shows on the front, back, right and left
sides. -/
private def certificateOf (cubes : List Cube) (fb lr : Fin cubes.length → Fin 3)
    (sf sr : Fin cubes.length → Bool) : Certificate :=
  List.ofFn fun q => (faceColor (cubes.get q) (fb q) (sf q), faceColor (cubes.get q) (fb q) (!sf q),
    faceColor (cubes.get q) (lr q) (sr q), faceColor (cubes.get q) (lr q) (!sr q))

/-- **Completeness.** The certificate of a stacking of a well-formed instance passes. -/
private theorem check_complete {i : GeneralizedInstantInsanityInstance} (hw : WellFormed i)
    {fb lr : Fin i.2.length → Fin 3} {sf sr : Fin i.2.length → Bool} (hne : ∀ q, fb q ≠ lr q)
    (h₁ : ExactlyOnce i.1 fun q => faceColor (i.2.get q) (fb q) (sf q))
    (h₂ : ExactlyOnce i.1 fun q => faceColor (i.2.get q) (fb q) (!sf q))
    (h₃ : ExactlyOnce i.1 fun q => faceColor (i.2.get q) (lr q) (sr q))
    (h₄ : ExactlyOnce i.1 fun q => faceColor (i.2.get q) (lr q) (!sr q)) :
    check i (certificateOf i.2 fb lr sf sr) = true := by
  obtain ⟨n, cubes⟩ := i
  obtain ⟨hlen, hcol⟩ := hw
  dsimp only at hlen hcol hne h₁ h₂ h₃ h₄ ⊢
  have hcol' : ∀ c ∈ cubes, colorsOk n c = true := fun c hc => (colorsOk_iff n c).mpr (hcol c hc)
  have hlt : ∀ (q : Fin cubes.length) a s, faceColor (cubes.get q) a s < n := fun q =>
    faceColor_lt (hcol' _ (List.get_mem _ _))
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const]
  refine ⟨⟨⟨hlen, hcol'⟩, by simp [certificateOf], fun p hp => ?_⟩, fun k => ?_⟩
  · rw [List.mem_iff_getElem] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    have hj' : j < cubes.length := by simpa [certificateOf] using hj
    simp only [List.getElem_zip, certificateOf, List.getElem_ofFn, cubeOk, List.any_eq_true]
    refine ⟨(fb ⟨j, hj'⟩, lr ⟨j, hj'⟩, sf ⟨j, hj'⟩, sr ⟨j, hj'⟩),
      (mem_orientations _).mpr (hne _), ?_⟩
    simp [shows]
  · simp only [certificateOf, List.map_ofFn]
    rw [List.nodup_ofFn]
    fin_cases k
    · exact injective_of_exactlyOnce (fun q => hlt q _ _) h₁
    · exact injective_of_exactlyOnce (fun q => hlt q _ _) h₂
    · exact injective_of_exactlyOnce (fun q => hlt q _ _) h₃
    · exact injective_of_exactlyOnce (fun q => hlt q _ _) h₄

/-! ### Polynomial-time tests on decoded inputs -/

-- Each fixed orientation only projects fields of the cube and compares four colors.
private theorem checksCube {α : Type} [enc : BitstringEncoding α] {c : α → Cube}
    {e : α → ℕ × ℕ × ℕ × ℕ} (hc : Reads c) (he : Reads e) :
    Checks (fun z => cubeOk (c z) (e z) = true) := by
  have face (a : Fin 3) (s : Bool) : Reads (fun z => faceColor (c z) a s) := by
    have pair : Reads (fun z => oppositePair (c z) a) := by
      fin_cases a
      · exact hc.left
      · exact hc.right.left
      · exact hc.right.right
    cases s
    · exact pair.left
    · exact pair.right
  unfold cubeOk
  induction orientations with
  | nil => exact ⟨_, Cslib.Complexity.isPolyTime_const false, fun _ => Iff.rfl⟩
  | cons o os ih =>
    have ho : Checks (fun z => shows (c z) o (e z) = true) := by
      simp only [shows, Bool.and_eq_true, decide_eq_true_eq]
      exact ((((face o.1 o.2.2.1).eq he.left).both
        ((face o.1 (!o.2.2.1)).eq he.right.left)).both
        ((face o.2.1 o.2.2.2).eq he.right.right.left)).both
        ((face o.2.1 (!o.2.2.2)).eq he.right.right.right)
    simpa only [List.any_cons, Bool.or_eq_true] using ho.or ih

-- The raw list map needs canonical entries, even when the certificate was noncanonical.
private theorem checksSide (k : Fin 4) : Checks (fun z : GeneralizedInstantInsanityInstance ×
    Certificate => (z.2.map (side k)).Nodup) := by
  have proj : PolyRaw (side k) := by
    fin_cases k
    · exact PolyRaw.fst
    · exact PolyRaw.snd.comp PolyRaw.fst
    · exact (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
    · exact (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd
  have canon : PolyCanonical Certificate := polyCanonical_list (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
  obtain ⟨_, hC, eC⟩ := canon
  obtain ⟨_, hM, eM⟩ := PolyRaw.listMap (α := Certificate) (f := fun _ => side k) PolyRaw.id
    (PolyRaw.snd.comp proj)
  refine ⟨_, BanksWinner.polyNodupRaw true ((polyAfterFrame.comp hC).comp hM), ?_⟩
  intro s z hz
  simp only [Function.comp_apply, eC _ _ (decode_pair_fields hz).2, eM,
    BanksWinner.nodupRaw_nat (bitDecode_bitEncode _), decide_eq_true_eq]

private theorem checkPoly : Checks (fun z : GeneralizedInstantInsanityInstance × Certificate =>
    check z.1 z.2 = true) := by
  let Input := GeneralizedInstantInsanityInstance × Certificate
  have input : Reads (fun z : Input => z) := source
  have n := input.left.left
  have cubes := input.left.right
  have c : Reads (fun z : Input × Cube => z.2) := source.right
  have colors := cubes.all (R := fun z a => colorsOk z.1.1 a = true) (by
    simp only [colorsOk_iff]
    exact (c.left.left.lt n.up).both ((c.left.right.lt n.up).both
      ((c.right.left.left.lt n.up).both ((c.right.left.right.lt n.up).both
        ((c.right.right.left.lt n.up).both (c.right.right.right.lt n.up))))))
  have placements := BusRouting.Reads.zip cubes input.right (p := fun _ a e => cubeOk a e = true)
    (checksCube source.right.left source.right.right)
  have sides : Checks (fun z : Input => ∀ k : Fin 4, (z.2.map (side k)).Nodup) := by
    simpa [Fin.forall_fin_succ] using
      (checksSide 0).and ((checksSide 1).and ((checksSide 2).and (checksSide 3)))
  simpa only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const, List.forall₂_iff_zip, Prod.forall] using
    ((Checks.and (cubes.lenEq n) colors).and placements).and sides

/-! ### The certificate is short -/

/-- **The certificate is short.** The certificate of a stacking of a well-formed instance is at
most `14 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le {x : List Bool} {i : GeneralizedInstantInsanityInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (fb lr : Fin i.2.length → Fin 3)
    (sf sr : Fin i.2.length → Bool) :
    (bitEncode (certificateOf i.2 fb lr sf sr)).length ≤ 14 * (x.length + 1) ^ 2 := by
  obtain ⟨n, cubes⟩ := i
  obtain ⟨hlen, hcol⟩ := hw
  dsimp only at hlen hcol fb lr sf sr ⊢
  have hcx : cubes.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx
  have hcol' : ∀ c ∈ cubes, colorsOk n c = true := fun c hc => (colorsOk_iff n c).mpr (hcol c hc)
  have hsz : ∀ (q : Fin cubes.length) a s, (faceColor (cubes.get q) a s).size ≤ x.length :=
    fun q a s => Nat.size_le.mpr ((faceColor_lt (hcol' _ (List.get_mem _ _)) a s).trans
      ((hlen ▸ hcx).trans_lt Nat.lt_two_pow_self))
  refine (length_bitEncode_list_le (m := 7 * x.length + 3) fun e he => ?_).trans ?_
  · obtain ⟨q, rfl⟩ := List.mem_ofFn.mp he
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have hf := hsz q (fb q) (sf q)
    have hb := hsz q (fb q) (!sf q)
    have hr := hsz q (lr q) (sr q)
    have hl := hsz q (lr q) (!sr q)
    omega
  · simp only [certificateOf, List.length_ofFn]
    nlinarith

/-- **GENERALIZED INSTANT INSANITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem generalizedInstantInsanity_mem_NP :
    generalizedInstantInsanityDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hi : PolyDecodable GeneralizedInstantInsanityInstance :=
    polyDecodable_prod hn (polyDecodable_list (polyDecodable_prod hp (polyDecodable_prod hp hp)))
  have hc : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hp))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ GeneralizedInstantInsanityFeasible i)
    (check := fun i c => check i c = true) hi hc (Polynomial.C 14 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ => check_sound) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := GeneralizedInstantInsanityInstance) x <;>
      simp [generalizedInstantInsanityDec, hx]
  · obtain ⟨hw, fb, lr, sf, sr, hne, h₁, h₂, h₃, h₄⟩ := hg
    exact ⟨certificateOf i.2 fb lr sf sr, check_complete hw hne h₁ h₂ h₃ h₄,
      by simpa using length_certificateOf_le hx hw fb lr sf sr⟩

end MetaMathlibExt.Complexity.NPComplete.GeneralizedInstantInsanity

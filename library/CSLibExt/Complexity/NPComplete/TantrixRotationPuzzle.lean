/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleDefs
public import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to the Tantrix rotation puzzle

The theorem `satDec_polyManyOneRed_tantrixRotationPuzzle` reduces SAT to the puzzle
by composing a reduction to dense SAT with a polynomial-time grid construction.
Horizontal wires carry the assignment. Each literal column reads one variable, and the
bottom row checks that every terminated clause contains a satisfied literal.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding

private abbrev Pos := ℕ × ℕ
private abbrev Rot := Fin 6
private abbrev Site := Fin 21
private abbrev Arm := Fin 4
private abbrev Kind := Fin 7

private def adjacent (p q : Pos) (e : Rot) : Prop :=
  (q.1 : ℤ) = p.1 + (edgeDir e).1 ∧ (q.2 : ℤ) = p.2 + (edgeDir e).2

private instance instDecidableAdjacent (p q : Pos) (e : Rot) : Decidable (adjacent p q e) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def paint (t : List ℕ) (r e : Rot) : ℕ := colorAt t r e

private def localPos (v : Site) : Pos :=
  ![(4, 4), (5, 4), (6, 4), (7, 4), (7, 5), (8, 4), (4, 3),
    (4, 2), (4, 1), (5, 2), (4, 0), (3, 4), (2, 4), (1, 4),
    (1, 3), (0, 4), (4, 5), (4, 6), (4, 7), (3, 6), (4, 8)] v

private def site (a : Arm) (j : Fin 5) : Site := ⟨1 + 5 * a.val + j.val, by omega⟩

-- The arms are listed east, south, west and north.
private def dir (a : Arm) : Rot := ![1, 2, 4, 5] a

private def spoke (k : Kind) (a : Arm) : List ℕ :=
  ![![[0, 0, 1, 1, 2, 2], [0, 1, 0, 1, 2, 2], [0, 0, 1, 1, 2, 2], [0, 1, 0, 2, 2, 1]],
    ![[0, 0, 1, 1, 2, 2], [0, 0, 1, 1, 2, 2], [0, 0, 1, 1, 2, 2], [0, 0, 1, 1, 2, 2]],
    ![[0, 0, 1, 1, 2, 2], [0, 0, 1, 1, 2, 2], [0, 0, 2, 2, 1, 1], [0, 1, 0, 2, 1, 2]],
    ![[0, 0, 1, 1, 2, 2], [0, 0, 1, 1, 2, 2], [0, 0, 1, 1, 2, 2], [0, 1, 1, 2, 0, 2]],
    ![[0, 0, 1, 1, 2, 2], [0, 0, 1, 1, 2, 2], [0, 0, 1, 1, 2, 2], [0, 1, 1, 2, 0, 2]],
    ![[0, 0, 1, 1, 2, 2], [0, 0, 1, 2, 1, 2], [0, 0, 1, 2, 1, 2], [0, 1, 1, 2, 0, 2]],
    ![[0, 0, 1, 1, 2, 2], [0, 0, 1, 2, 1, 2], [0, 0, 1, 1, 2, 2], [0, 1, 1, 2, 0, 2]]] k a

private def center (k : Kind) : List ℕ :=
  if k = 0 then [0, 0, 1, 2, 2, 1] else [0, 0, 1, 1, 2, 2]

private def codec (k : Kind) (a : Arm) : Fin 4 :=
  ![![0, 2, 2, 0], ![0, 3, 0, 3], ![0, 0, 0, 0], ![1, 0, 1, 0],
    ![1, 0, 1, 1], ![0, 0, 1, 0], ![0, 0, 0, 0]] k a

private def decodeColor (m : Fin 4) (u : ℕ) : Bool :=
  ![u == 1, u != 1, u != 0, u == 0] m

private def entryTile : List ℕ := [0, 0, 1, 1, 2, 2]
private def guardTile : List ℕ := [0, 0, 3, 1, 1, 3]

private def exitTile (m : Fin 4) : List ℕ :=
  if m = 1 then [0, 0, 1, 2, 2, 1] else entryTile

private def cornerTile (m : Fin 4) : List ℕ :=
  ![[0, 2, 0, 2, 1, 1], [0, 1, 0, 1, 2, 2], [0, 0, 2, 1, 2, 1], [0, 1, 0, 1, 2, 2]] m

private def armTile (k : Kind) (a : Arm) (j : Fin 5) : List ℕ :=
  ![spoke k a, entryTile, exitTile (codec k a), cornerTile (codec k a), guardTile] j

private def palette (k : Kind) (i : Site) : List ℕ :=
  if i = 0 then center k else
    armTile k ⟨(i.val - 1) / 5, by omega⟩ ⟨(i.val - 1) % 5, by omega⟩

private def links : List (Site × Site × Rot) :=
  [(0, 1, 1), (0, 6, 2), (0, 11, 4), (0, 16, 5), (1, 2, 1), (1, 6, 3), (2, 3, 1),
   (2, 4, 0), (3, 4, 5), (3, 5, 1), (6, 7, 2), (7, 8, 2), (7, 9, 1), (8, 9, 0),
   (8, 10, 2), (11, 12, 4), (11, 16, 0), (12, 13, 4), (12, 14, 3), (13, 14, 2), (13, 15, 4),
   (16, 17, 5), (17, 18, 5), (17, 19, 4), (18, 19, 3), (18, 20, 5)]

set_option maxRecDepth 10000 in
private theorem local_adjacency (i j : Site) (e : Rot) :
    adjacent (localPos i) (localPos j) e ↔
      (i, j, e) ∈ links ∨ (j, i, e + 3) ∈ links := by
  revert i j e
  decide +kernel

private def matchLink (k : Kind) (r : Site → Rot) (p : Site × Site × Rot) : Prop :=
  paint (palette k p.1) (r p.1) p.2.2 = paint (palette k p.2.1) (r p.2.1) (p.2.2 + 3)

private def localFits (k : Kind) (r : Site → Rot) : Prop :=
  ∀ p ∈ links, matchLink k r p

private def tailFits (d : Rot) (m : Fin 4) (u : ℕ)
    (a b c p : Rot) : Prop :=
  u = paint entryTile a (d + 3) ∧
  paint entryTile a d = paint (exitTile m) b (d + 3) ∧
  paint entryTile a (d + 5) = paint (cornerTile m) c (d + 2) ∧
  paint (exitTile m) b (d + 4) = paint (cornerTile m) c (d + 1) ∧
  paint (exitTile m) b d = paint guardTile p (d + 3)

private instance instDecidableTailFits (d : Rot) (m : Fin 4) (u : ℕ) (a b c p : Rot) :
    Decidable (tailFits d m u a b c p) :=
  inferInstanceAs (Decidable (_ ∧ _))

-- A triangle converts a three-color signal to a bit. The guard removes color 2 at its exit
-- and swaps colors 0 and 1, so an external port encodes the complement of its logical bit.
set_option maxRecDepth 10000 in
private theorem adapter (d : Rot) (m : Fin 4) (u : Fin 3) (v : Fin 4) :
    (∃ a b c p, tailFits d m u a b c p ∧ paint guardTile p d = v.val) ↔
      v.val = (!decodeColor m u).toNat := by
  revert d m u v
  decide +kernel

private def innerColor (k : Kind) (a : Arm) (r : Rot) : ℕ :=
  paint (spoke k a) r (dir a)

private def wing (k : Kind) (c : Rot) (a b : Arm) (e : Rot)
    (x y : Bool) (r s : Rot) : Prop :=
  paint (center k) c (dir a) = paint (spoke k a) r (dir a + 3) ∧
  paint (center k) c (dir b) = paint (spoke k b) s (dir b + 3) ∧
  paint (spoke k a) r e = paint (spoke k b) s (e + 3) ∧
  decodeColor (codec k a) (innerColor k a r) = x ∧
  decodeColor (codec k b) (innerColor k b s) = y

private instance instDecidableWing (k : Kind) (c : Rot) (a b : Arm) (e : Rot)
    (x y : Bool) (r s : Rot) : Decidable (wing k c a b e x y r s) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def signature (k : Kind) (e s w n : Bool) : Prop :=
  ∃ c : Rot, (∃ r t, wing k c 0 1 3 e s r t) ∧ (∃ r t, wing k c 2 3 0 w n r t)

private instance instDecidableSignature (k : Kind) (e s w n : Bool) :
    Decidable (signature k e s w n) :=
  inferInstanceAs (Decidable (∃ _ : Rot, _ ∧ _))

private def scanRule (k : Kind) (e w n : Bool) : Prop :=
  if k = 2 then e = w
  else if k = 3 then e = (w || n)
  else if k = 4 then e = (w || !n)
  else if k = 5 then e = false ∧ w = true
  else e = false

private instance instDecidableScanRule (k : Kind) (e w n : Bool) :
    Decidable (scanRule k e w n) := by unfold scanRule; infer_instance

set_option maxRecDepth 10000 in
private theorem wire_signature (e s w n : Bool) :
    (signature 0 e s w n ↔ e = w ∧ s = n) ∧
      (signature 1 e s w n ↔ e = w ∧ s = n ∧ w = n) := by
  revert e s w n
  decide +kernel

set_option maxRecDepth 10000 in
private theorem scan_signature (k : Kind) (e w n : Bool) (hk : 2 ≤ k.val) :
    (∃ s, signature k e s w n) ↔ scanRule k e w n := by
  revert k e w n
  decide +kernel

private theorem spoke_color_lt (k : Kind) (a : Arm) (r : Rot) :
    innerColor k a r < 3 := by
  revert k a r
  decide +kernel

private theorem guard_color_lt (r d : Rot) : paint guardTile r d < 4 := by
  revert r d
  decide +kernel

private theorem forall_arm {P : Arm → Prop} :
    (∀ a, P a) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  refine ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, ?_⟩
  rintro ⟨h₀, h₁, h₂, h₃⟩ a
  fin_cases a <;> assumption

private def spokesFit (k : Kind) (r : Site → Rot) : Prop :=
  (∀ a, paint (center k) (r 0) (dir a) =
    paint (spoke k a) (r (site a 0)) (dir a + 3)) ∧
  paint (spoke k 0) (r (site 0 0)) 3 = paint (spoke k 1) (r (site 1 0)) 0 ∧
  paint (spoke k 2) (r (site 2 0)) 0 = paint (spoke k 3) (r (site 3 0)) 3

private def tailsFit (k : Kind) (r : Site → Rot) : Prop :=
  ∀ a, tailFits (dir a) (codec k a) (innerColor k a (r (site a 0)))
    (r (site a 1)) (r (site a 2)) (r (site a 3)) (r (site a 4))

private theorem local_split (k : Kind) (r : Site → Rot) :
    localFits k r ↔ spokesFit k r ∧ tailsFit k r := by
  simp only [localFits, links, List.forall_mem_cons,
    matchLink, spokesFit, tailsFit, forall_arm, tailFits, innerColor]
  simp only [palette, site, armTile, dir, Fin.isValue]
  tauto

private def port (r : Site → Rot) (a : Arm) : ℕ :=
  paint guardTile (r (site a 4)) (dir a)

private def bitAt (r : Site → Rot) (a : Arm) : Bool := port r a == 0

private theorem read_port {k : Kind} {r : Site → Rot} (h : tailsFit k r) (a : Arm) :
    port r a = (!decodeColor (codec k a) (innerColor k a (r (site a 0)))).toNat := by
  let u : Fin 3 := ⟨_, spoke_color_lt k a (r (site a 0))⟩
  let v : Fin 4 := ⟨_, guard_color_lt (r (site a 4)) (dir a)⟩
  exact (adapter (dir a) (codec k a) u v).mp
    ⟨_, _, _, _, h a, rfl⟩

private theorem bitAt_eq {k : Kind} {r : Site → Rot} (h : tailsFit k r) (a : Arm) :
    bitAt r a = decodeColor (codec k a) (innerColor k a (r (site a 0))) := by
  rw [bitAt, read_port h a]
  cases decodeColor (codec k a) (innerColor k a (r (site a 0))) <;> rfl

private theorem port_eq {k : Kind} {r : Site → Rot} (h : localFits k r) (a : Arm) :
    port r a = (!(bitAt r a)).toNat := by
  have ht := ((local_split k r).mp h).2
  rw [bitAt_eq ht, read_port ht]

private theorem signature_of_fits {k : Kind} {r : Site → Rot} (h : localFits k r) :
    signature k (bitAt r 0) (bitAt r 1) (bitAt r 2) (bitAt r 3) := by
  obtain ⟨⟨hc, h₀, h₁⟩, ht⟩ := (local_split k r).mp h
  refine ⟨r 0, ⟨_, _, hc 0, hc 1, h₀, (bitAt_eq ht 0).symm, (bitAt_eq ht 1).symm⟩,
    ⟨_, _, hc 2, hc 3, h₁, (bitAt_eq ht 2).symm, (bitAt_eq ht 3).symm⟩⟩

private def assemble (c : Rot) (r : Arm → Fin 5 → Rot) (i : Site) : Rot :=
  if i = 0 then c else r ⟨(i.val - 1) / 5, by omega⟩ ⟨(i.val - 1) % 5, by omega⟩

private theorem assemble_center (c : Rot) (r : Arm → Fin 5 → Rot) :
    assemble c r 0 = c := by simp [assemble]

private theorem assemble_site (c : Rot) (r : Arm → Fin 5 → Rot) (a : Arm) (j : Fin 5) :
    assemble c r (site a j) = r a j := by
  have hn : site a j ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [site] at this
  rw [assemble, ite_eq_right hn]
  congr 1 <;> apply Fin.ext <;> simp only [site] <;> omega

private theorem fits_of_signature {k : Kind} {e s w n : Bool} (h : signature k e s w n) :
    ∃ r : Site → Rot, localFits k r ∧
      (∀ a, port r a = (!(![e, s, w, n] a)).toNat) := by
  rcases h with ⟨c, ⟨re, rs, he, hs, hes, hve, hvs⟩, ⟨rw, rn, hw, hn, hwn, hvw, hvn⟩⟩
  let first : Arm → Rot := ![re, rs, rw, rn]
  let bits : Arm → Bool := ![e, s, w, n]
  have hval (a : Arm) : decodeColor (codec k a) (innerColor k a (first a)) = bits a := by
    fin_cases a <;> assumption
  have hmatch (a : Arm) :
      paint (center k) c (dir a) = paint (spoke k a) (first a) (dir a + 3) := by
    fin_cases a <;> assumption
  have htail (a : Arm) : ∃ j₁ j₂ j₃ j₄,
      tailFits (dir a) (codec k a) (innerColor k a (first a)) j₁ j₂ j₃ j₄ ∧
        paint guardTile j₄ (dir a) = (!(bits a)).toNat := by
    let u : Fin 3 := ⟨_, spoke_color_lt k a (first a)⟩
    let v : Fin 4 := ⟨(!(bits a)).toNat, by cases bits a <;> decide⟩
    exact (adapter (dir a) (codec k a) u v).mpr (by
      change (!(bits a)).toNat = (!decodeColor (codec k a) (innerColor k a (first a))).toNat
      rw [hval])
  choose j₁ j₂ j₃ j₄ ht hp using htail
  let r := assemble c (fun a => ![first a, j₁ a, j₂ a, j₃ a, j₄ a])
  refine ⟨r, (local_split k r).mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [spokesFit, r, assemble_center, assemble_site]
    exact ⟨hmatch, hes, hwn⟩
  · intro a
    simp only [r, assemble_site]
    exact ht a
  · intro a
    simp only [port, r, assemble_site]
    exact hp a

/-! ### Realizing a grid of port relations -/

private def location (p : Pos) (i : Site) : Pos :=
  (9 * p.1 + (localPos i).1, 9 * p.2 + (localPos i).2)

private theorem pos_inj (p q : Pos) (i j : Site) (he : location p i = location q j) :
    p = q ∧ i = j := by
  have hlocal : ∀ i : Site, (localPos i).1 < 9 ∧ (localPos i).2 < 9 := by decide
  have hinj : ∀ i j : Site, localPos i = localPos j → i = j := by decide
  have hi := hlocal i
  have hj := hlocal j
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [location] at hx hy
  exact ⟨Prod.ext (by omega) (by omega), hinj _ _ (Prod.ext (by omega) (by omega))⟩

private def localDiff (i j : Site) (e : Rot) : ℤ × ℤ :=
  ((localPos i).1 + (edgeDir e).1 - (localPos j).1,
    (localPos i).2 + (edgeDir e).2 - (localPos j).2)

set_option maxRecDepth 10000 in
private theorem offset_table (i j : Site) (e : Rot) :
    (localDiff i j e).1 % 9 = 0 → (localDiff i j e).2 % 9 = 0 →
      localDiff i j e = (0, 0) ∨
      (i = 5 ∧ j = 15 ∧ e = 1 ∧ localDiff i j e = (9, 0)) ∨
      (i = 15 ∧ j = 5 ∧ e = 4 ∧ localDiff i j e = (-9, 0)) ∨
      (i = 20 ∧ j = 10 ∧ e = 5 ∧ localDiff i j e = (0, 9)) ∨
      (i = 10 ∧ j = 20 ∧ e = 2 ∧ localDiff i j e = (0, -9)) := by
  revert i j e
  decide +kernel

private theorem opposite_twice (e : Rot) : e + 3 + 3 = e := by
  revert e
  decide +kernel

private theorem neighbors (p q : Pos) (i j : Site) (e : Rot)
    (h : adjacent (location p i) (location q j) e) :
    (p = q ∧ adjacent (localPos i) (localPos j) e) ∨
    (i = 5 ∧ j = 15 ∧ e = 1 ∧ q = (p.1 + 1, p.2)) ∨
    (i = 15 ∧ j = 5 ∧ e = 4 ∧ p = (q.1 + 1, q.2)) ∨
    (i = 20 ∧ j = 10 ∧ e = 5 ∧ q = (p.1, p.2 + 1)) ∨
    (i = 10 ∧ j = 20 ∧ e = 2 ∧ p = (q.1, q.2 + 1)) := by
  have hx : (localDiff i j e).1 = 9 * ((q.1 : ℤ) - p.1) := by
    have := h.1
    simp only [localDiff, location, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this ⊢
    omega
  have hy : (localDiff i j e).2 = 9 * ((q.2 : ℤ) - p.2) := by
    have := h.2
    simp only [localDiff, location, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this ⊢
    omega
  rcases offset_table i j e (by rw [hx]; omega) (by rw [hy]; omega) with
    h₀ | ⟨hi, hj, he, h₁⟩ | ⟨hi, hj, he, h₁⟩ | ⟨hi, hj, he, h₁⟩ | ⟨hi, hj, he, h₁⟩
  · have h₁ := congrArg Prod.fst h₀
    have h₂ := congrArg Prod.snd h₀
    refine Or.inl ⟨Prod.ext (by omega) (by omega), ?_⟩
    simp only [localDiff] at h₁ h₂
    exact ⟨by omega, by omega⟩
  all_goals
    have h₁x := congrArg Prod.fst h₁
    have h₁y := congrArg Prod.snd h₁
    dsimp only at h₁x h₁y
    first
    | exact Or.inr (Or.inl ⟨hi, hj, he, Prod.ext (by omega) (by omega)⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨hi, hj, he, Prod.ext (by omega) (by omega)⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, hj, he, Prod.ext (by omega) (by omega)⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hi, hj, he, Prod.ext (by omega) (by omega)⟩)))

private def block (p : Pos) (k : Kind) : TantrixRotationPuzzleInstance :=
  (List.finRange 21).map fun i => (location p i, palette k i)

private def grid (w h : ℕ) (kind : Pos → Kind) : TantrixRotationPuzzleInstance :=
  ((List.range w) ×ˢ (List.range h)).flatMap fun p => block p (kind p)

private theorem mem_grid {w h : ℕ} {kind : Pos → Kind} {t : Pos × List ℕ} :
    t ∈ grid w h kind ↔
      ∃ p : Pos, p.1 < w ∧ p.2 < h ∧ ∃ i : Site, (location p i, palette (kind p) i) = t := by
  simp [grid, block, List.mem_product, and_assoc]

private theorem grid_wellFormed (w h : ℕ) (kind : Pos → Kind) :
    WellFormed (grid w h kind) := by
  constructor
  · simp only [grid, List.map_flatMap, block, List.map_map, Function.comp_def]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro p _
      exact (List.nodup_finRange _).map (fun _ _ he => (pos_inj _ _ _ _ he).2)
    · apply (List.nodup_range.product List.nodup_range).imp
      intro p q hne
      simp only [List.disjoint_left, List.mem_map, List.mem_finRange, true_and]
      rintro _ ⟨i, rfl⟩ ⟨j, he⟩
      exact hne (pos_inj _ _ _ _ he).1.symm
  · rintro t ht
    obtain ⟨p, _, _, i, rfl⟩ := mem_grid.mp ht
    have htile : ∀ (k : Kind) (i : Site), IsTantrixTile (palette k i) := by
      unfold IsTantrixTile
      decide
    exact htile (kind p) i

private def boardFits (i : TantrixRotationPuzzleInstance) (r : Pos → Rot) : Prop :=
  ∀ p ∈ i, ∀ q ∈ i, ∀ e : Rot, adjacent p.1 q.1 e →
    paint p.2 (r p.1) e = paint q.2 (r q.1) (e + 3)

private theorem feasible_matches {i : TantrixRotationPuzzleInstance}
    (hw : (i.map Prod.fst).Nodup) :
    TantrixRotationPuzzleFeasible i ↔ ∃ r, boardFits i r := by
  constructor
  · rintro ⟨r, hr⟩
    let r' (p : Pos) : Rot :=
      ⟨r ((i.map Prod.fst).idxOf p) % 6, Nat.mod_lt _ (by decide)⟩
    refine ⟨r', ?_⟩
    intro p hp q hq e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have hi (l : ℕ) (hl : l < i.length) : (i.map Prod.fst).idxOf i[l].1 = l := by
      have hm : l < (i.map Prod.fst).length := by simpa using hl
      have heq : (i.map Prod.fst)[l] = i[l].1 := List.getElem_map Prod.fst
      rw [← heq, hw.idxOf_getElem]
    have hh := hr j hj k hk e e.isLt
    simp only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at hh
    have he' := hh he.1 he.2
    simp only [paint, r', hi j hj, hi k hk, colorAt, Nat.add_mod_mod]
    exact he'
  · rintro ⟨r, hr⟩
    refine ⟨fun j => r (i.getD j ((0, 0), [])).1, ?_⟩
    intro j hj k hk e he h₁ h₂
    simp only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at h₁ h₂ ⊢
    exact hr _ (List.getElem_mem hj) _ (List.getElem_mem hk) ⟨e, he⟩ ⟨h₁, h₂⟩

private def wired (w h : ℕ) (kind : Pos → Kind) : Prop :=
  ∃ b : Pos → Arm → Bool,
    (∀ x < w, ∀ y < h, signature (kind (x, y))
      (b (x, y) 0) (b (x, y) 1) (b (x, y) 2) (b (x, y) 3)) ∧
    (∀ x, x + 1 < w → ∀ y < h, b (x, y) 0 = b (x + 1, y) 2) ∧
    (∀ x < w, ∀ y, y + 1 < h → b (x, y) 3 = b (x, y + 1) 1)

private theorem adjacent_location (p : Pos) (i j : Site) (e : Rot) :
    adjacent (location p i) (location p j) e ↔ adjacent (localPos i) (localPos j) e := by
  simp only [adjacent, location, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  omega

private theorem east_neighbor (x y : ℕ) :
    adjacent (location (x, y) 5) (location (x + 1, y) 15) 1 := by
  change (↑(9 * (x + 1) + 0) : ℤ) = ↑(9 * x + 8) + 1 ∧
    (↑(9 * y + 4) : ℤ) = ↑(9 * y + 4) + 0
  omega

private theorem north_neighbor (x y : ℕ) :
    adjacent (location (x, y) 20) (location (x, y + 1) 10) 5 := by
  change (↑(9 * x + 4) : ℤ) = ↑(9 * x + 4) + 0 ∧
    (↑(9 * (y + 1) + 0) : ℤ) = ↑(9 * y + 8) + 1
  omega

private theorem grid_wired (w h : ℕ) (kind : Pos → Kind) :
    TantrixRotationPuzzleFeasible (grid w h kind) ↔ wired w h kind := by
  rw [feasible_matches (grid_wellFormed w h kind).1]
  have hmem (p : Pos) (hx : p.1 < w) (hy : p.2 < h) (i : Site) :
      (location p i, palette (kind p) i) ∈ grid w h kind :=
    mem_grid.mpr ⟨p, hx, hy, i, rfl⟩
  constructor
  · rintro ⟨rot, hr⟩
    let r (p : Pos) (i : Site) := rot (location p i)
    have hf (p : Pos) (hx : p.1 < w) (hy : p.2 < h) : localFits (kind p) (r p) := by
      rintro ⟨i, j, e⟩ he
      exact hr _ (hmem p hx hy i) _ (hmem p hx hy j) e
        ((adjacent_location p i j e).mpr ((local_adjacency i j e).mpr (Or.inl he)))
    refine ⟨fun p => bitAt (r p), fun x hx y hy => signature_of_fits (hf (x, y) hx hy), ?_, ?_⟩
    · intro x hx y hy
      have hx' : x < w := by omega
      have hm := hr _ (hmem (x, y) hx' hy 5) _ (hmem (x + 1, y) hx hy 15) 1
        (east_neighbor x y)
      change port (r (x, y)) 0 = port (r (x + 1, y)) 2 at hm
      exact congrArg (· == 0) hm
    · intro x hx y hy
      have hy' : y < h := by omega
      have hm := hr _ (hmem (x, y) hx hy' 20) _ (hmem (x, y + 1) hx hy 10) 5
        (north_neighbor x y)
      change port (r (x, y)) 3 = port (r (x, y + 1)) 1 at hm
      exact congrArg (· == 0) hm
  · rintro ⟨b, hb, he, hn⟩
    have hex (p : Pos) :
        ∃ r : Site → Rot, p.1 < w → p.2 < h →
          localFits (kind p) r ∧ (∀ a, port r a = (!(b p a)).toNat) := by
      by_cases hp : p.1 < w ∧ p.2 < h
      · obtain ⟨r, hf, hr⟩ := fits_of_signature (hb p.1 hp.1 p.2 hp.2)
        have heq : ![b p 0, b p 1, b p 2, b p 3] = b p := by
          funext a
          fin_cases a <;> rfl
        rw [heq] at hr
        exact ⟨r, fun _ _ => ⟨hf, hr⟩⟩
      · exact ⟨fun _ => 0, fun hx hy => (hp ⟨hx, hy⟩).elim⟩
    choose r hr using hex
    let f (t : Pos × Site) := location t.1 t.2
    have hf : Function.Injective f := fun p q hp =>
      Prod.ext (pos_inj _ _ _ _ hp).1 (pos_inj _ _ _ _ hp).2
    let rot := Function.extend f (fun t => r t.1 t.2) (fun _ => 0)
    have hrot (p : Pos) (i : Site) : rot (location p i) = r p i :=
      hf.extend_apply _ _ (p, i)
    refine ⟨rot, ?_⟩
    intro u hu v hv e hadj
    obtain ⟨p, hpx, hpy, i, rfl⟩ := mem_grid.mp hu
    obtain ⟨q, hqx, hqy, j, rfl⟩ := mem_grid.mp hv
    simp only [hrot]
    rcases neighbors p q i j e hadj with
      ⟨rfl, hl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rcases (local_adjacency i j e).mp hl with hm | hm
      · exact (hr p hpx hpy).1 _ hm
      · have hh := ((hr p hpx hpy).1 _ hm).symm
        simpa only [matchLink, opposite_twice] using hh
    · change port (r p) 0 = port (r (p.1 + 1, p.2)) 2
      rw [(hr p hpx hpy).2, (hr _ hqx hqy).2, he _ hqx _ hpy]
    · change port (r (q.1 + 1, q.2)) 2 = port (r q) 0
      rw [(hr _ hpx hpy).2, (hr q hqx hqy).2, he _ hpx _ hqy]
    · change port (r p) 3 = port (r (p.1, p.2 + 1)) 1
      rw [(hr p hpx hpy).2, (hr _ hqx hqy).2, hn _ hpx _ hqy]
    · change port (r (q.1, q.2 + 1)) 1 = port (r q) 3
      rw [(hr _ hpx hpy).2, (hr q hqx hqy).2, hn _ hqx _ hpy]

/-! ### The circuit for a dense formula -/

open Cslib.Complexity.DenseSAT

-- A record stores the two bits of a slot and the slot's variable index.
private abbrev Record := Bool × Bool × ℕ

private def records : List Bool → ℕ → List Record
  | a :: b :: rest, j => (a, b, j) :: records rest (if a || b then j + 1 else 0)
  | _, _ => []

private theorem record_bound (w : List Bool) (j : ℕ) :
    ∀ r ∈ records w j, r.2.2 < j + w.length := by
  induction w, j using records.induct with
  | case1 a b w j ih =>
    simp only [records, List.mem_cons, List.length_cons]
    rintro r (rfl | hr)
    · change j < j + (w.length + 1 + 1)
      omega
    · have := ih r hr
      split at this <;> omega
  | case2 w j h =>
    simp [records.eq_2 w j h]

private def step (r : Record) (s n : Bool) : Bool :=
  if r.1 then s || (n != r.2.1) else s && r.2.1

private def pass (r : Record) (s : Bool) : Bool := r.1 || r.2.1 || s

private def scan (a : ℕ → Bool) : List Record → Bool → Bool
  | [], _ => true
  | r :: rs, s => pass r s && scan a rs (step r s (a r.2.2))

private theorem scan_eval (w : List Bool) (j : ℕ) (f : Bool) (a : List Bool) (v : ℕ → Bool)
    (ha : ∀ k < j + w.length, a[k]? = some (v k)) :
    scan v (records w j) f = evalIdx w a j f := by
  induction w, j using records.induct generalizing f with
  | case1 b c w j ih =>
    have hj := ha j (by simp)
    have ht (s : Bool) := ih s (by
      intro k hk
      apply ha
      simp only [List.length_cons]
      split at hk <;> omega)
    rw [records, scan, ht]
    cases b <;> cases c <;> simp [pass, step, evalIdx, hj]
  | case2 w j h =>
    rcases w with _ | ⟨b, _ | ⟨c, w⟩⟩
    · rfl
    · cases b <;> rfl
    · exact (h b c w rfl).elim

private theorem scan_states (a : ℕ → Bool) (rs : List Record) (s : Bool) :
    scan a rs s = true ↔ ∃ state : ℕ → Bool, state 0 = s ∧
      ∀ j (h : j < rs.length),
        state (j + 1) = step rs[j] (state j) (a rs[j].2.2) ∧ pass rs[j] (state j) = true := by
  induction rs generalizing s with
  | nil =>
    refine ⟨fun _ => ⟨fun _ => s, rfl, ?_⟩, fun _ => rfl⟩
    intro j hj
    exact (Nat.not_lt_zero j hj).elim
  | cons r rs ih =>
    simp only [scan, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hp, st, h₀, hs⟩
      refine ⟨fun j => match j with | 0 => s | n + 1 => st n, rfl, ?_⟩
      intro j hj
      cases j with
      | zero => exact ⟨h₀, hp⟩
      | succ j => exact hs j (by simpa using hj)
    · rintro ⟨st, rfl, hs⟩
      have hh := hs 0 (by simp)
      exact ⟨hh.2, fun j => st (j + 1), hh.1,
        fun j hj => hs (j + 1) (by simpa using hj)⟩

private def scanKind (r : Record) : Kind :=
  if r.1 then (if r.2.1 then 4 else 3) else (if r.2.1 then 2 else 5)

private theorem scanKind_bound (r : Record) : 2 ≤ (scanKind r).val := by
  have h : ∀ a b : Bool, 2 ≤ (scanKind (a, b, 0)).val := by decide
  exact h r.1 r.2.1

private theorem scanKind_rule (r : Record) (e w n : Bool) :
    scanRule (scanKind r) e w n ↔ e = step r w n ∧ pass r w = true := by
  have h : ∀ a b e w n : Bool, scanRule (scanKind (a, b, 0)) e w n ↔
      e = step (a, b, 0) w n ∧ pass (a, b, 0) w = true := by decide
  exact h r.1 r.2.1 e w n

private def cell (rs : List Record) (p : Pos) : Kind :=
  if p.1 = 0 then (if p.2 = 0 then 6 else 0) else
    let r := rs.getD (p.1 - 1) (false, true, 0)
    if p.2 = 0 then scanKind r else if p.2 = r.2.2 + 1 then 1 else 0

private theorem top_rule (rs : List Record) (x y : ℕ) (hy : y ≠ 0) (e s w n : Bool) :
    signature (cell rs (x, y)) e s w n ↔
      e = w ∧ s = n ∧ (cell rs (x, y) = 1 → w = n) := by
  have h := wire_signature e s w n
  by_cases hx : x = 0
  · simpa [cell, hx, hy] using h.1
  · by_cases hj : y = (rs[x - 1]?.getD (false, true, 0)).2.2 + 1
    · simpa [cell, hx, hy, hj] using h.2
    · simpa [cell, hx, hy, hj] using h.1

private theorem cell_succ (rs : List Record) (j : ℕ) (hj : j < rs.length) :
    cell rs (j + 1, 0) = scanKind rs[j] := by
  simp [cell, List.getElem?_eq_getElem hj]

private theorem join_cell (rs : List Record) (j : ℕ) (hj : j < rs.length) :
    cell rs (j + 1, rs[j].2.2 + 1) = 1 := by
  simp [cell, List.getElem?_eq_getElem hj]

private theorem grid_scan (rows : ℕ) (rs : List Record) (hrows : ∀ r ∈ rs, r.2.2 < rows) :
    wired (rs.length + 1) (rows + 1) (cell rs) ↔ ∃ a, scan a rs false = true := by
  constructor
  · rintro ⟨b, hb, he, hn⟩
    have ht x (hx : x < rs.length + 1) y (hy : y < rows + 1) (hy₀ : y ≠ 0) :=
      (top_rule rs x y hy₀ _ _ _ _).mp (hb x hx y hy)
    have hrow (y : ℕ) (hy : y < rows + 1) (hy₀ : y ≠ 0) :
        ∀ x < rs.length + 1, b (x, y) 2 = b (0, y) 2 := by
      intro x
      induction x with
      | zero => simp
      | succ x ih =>
        intro hx
        rw [← he x hx y hy, (ht x (by omega) y hy hy₀).1, ih (by omega)]
    have hcol (x : ℕ) (hx : x < rs.length + 1) :
        ∀ y < rows + 1, b (x, y) 3 = b (x, 0) 3 := by
      intro y
      induction y with
      | zero => simp
      | succ y ih =>
        intro hy
        rw [← (ht x hx (y + 1) hy (by omega)).2.1, ← hn x hx y hy, ih (by omega)]
    let a (i : ℕ) := b (0, i + 1) 2
    have hread (j : ℕ) (hj : j < rs.length) : b (j + 1, 0) 3 = a rs[j].2.2 := by
      have hy : rs[j].2.2 + 1 < rows + 1 := Nat.succ_lt_succ (hrows _ (List.getElem_mem hj))
      rw [← hcol (j + 1) (by omega) _ hy, ← (ht _ (by omega) _ hy (by omega)).2.2
        (join_cell rs j hj), hrow _ hy (by omega) _ (by omega)]
    refine ⟨a, (scan_states a rs false).mpr ⟨fun j => b (j, 0) 0, ?_, ?_⟩⟩
    · have hh := hb 0 (by omega) 0 (by omega)
      change signature 6 _ _ _ _ at hh
      exact (scan_signature 6 _ _ _ (by decide)).mp ⟨_, hh⟩
    · intro j hj
      have hh := hb (j + 1) (by omega) 0 (by omega)
      rw [cell_succ rs j hj] at hh
      have hh' := (scanKind_rule rs[j] _ _ _).mp
        ((scan_signature _ _ _ _ (scanKind_bound rs[j])).mp ⟨_, hh⟩)
      rwa [← he j (by omega) 0 (by omega), hread j hj] at hh'
  · rintro ⟨a, ha⟩
    obtain ⟨st, hst, hstep⟩ := (scan_states a rs false).mp ha
    let read (x : ℕ) : Bool := if x = 0 then false
      else a (rs.getD (x - 1) (false, true, 0)).2.2
    have hread (j : ℕ) (hj : j < rs.length) : read (j + 1) = a rs[j].2.2 := by
      simp [read, List.getElem?_eq_getElem hj]
    have hbot (x : ℕ) :
        ∃ s, x < rs.length + 1 → signature (cell rs (x, 0))
          (st x) s (st (x - 1)) (read x) := by
      by_cases hx : x < rs.length + 1
      · cases x with
        | zero =>
          have hh := (scan_signature 6 (st 0) (st (0 - 1)) (read 0) (by decide)).mpr
            (by simpa [scanRule] using hst)
          obtain ⟨s, hs⟩ := hh
          exact ⟨s, fun _ => hs⟩
        | succ j =>
          have hj : j < rs.length := by omega
          have hh := (scan_signature (scanKind rs[j]) (st (j + 1)) (st j) (read (j + 1))
            (scanKind_bound _)).mpr ((scanKind_rule _ _ _ _).mpr (by
              rw [hread j hj]
              exact hstep j hj))
          obtain ⟨s, hs⟩ := hh
          exact ⟨s, fun _ => by simpa [cell_succ rs j hj] using hs⟩
      · exact ⟨false, fun h => (hx h).elim⟩
    choose sb hsb using hbot
    let b (p : Pos) : Arm → Bool :=
      if p.2 = 0 then ![st p.1, sb p.1, st (p.1 - 1), read p.1]
      else ![a (p.2 - 1), read p.1, a (p.2 - 1), read p.1]
    refine ⟨b, ?_, ?_, ?_⟩
    · intro x hx y hy
      by_cases h : y = 0
      · subst y
        simpa [b] using hsb x hx
      · simp only [b, h, ↓reduceIte]
        apply (top_rule rs x y h _ _ _ _).mpr
        refine ⟨rfl, rfl, ?_⟩
        intro hj
        rcases x with _ | j
        · simp [cell, h] at hj
        · have hj' : j < rs.length := by omega
          have hy' : y = rs[j].2.2 + 1 := by
            by_contra hn
            simp [cell, h, List.getElem?_eq_getElem hj', hn] at hj
          simp [hy', hread j hj']
    · intro x hx y hy
      by_cases h : y = 0 <;> simp [b, h]
    · intro x hx y hy
      by_cases h : y = 0 <;> simp [b, h]

private def puzzle (w : List Bool) : TantrixRotationPuzzleInstance :=
  let rs := records w 0
  grid (rs.length + 1) (w.length + 1) (cell rs)

private theorem puzzle_wellFormed (w : List Bool) : WellFormed (puzzle w) :=
  grid_wellFormed _ _ _

private theorem puzzle_correct (w : List Bool) :
    TantrixRotationPuzzleFeasible (puzzle w) ↔ Cslib.Complexity.DenseSAT.SAT w := by
  rw [puzzle, grid_wired, grid_scan _ _ (by simpa using record_bound w 0)]
  constructor
  · rintro ⟨a, ha⟩
    let v := (List.range w.length).map a
    have hv (j : ℕ) (hj : j < 0 + w.length) : v[j]? = some (a j) := by
      rw [List.getElem?_eq_getElem (by simp [v]; omega)]
      simp [v]
    exact ⟨v, (evalIdx_iff w [] v false (by simp [clauseSat_nil])).mp
      (by simpa only [List.length_nil, ← scan_eval w 0 false v a hv] using ha)⟩
  · rintro ⟨v, hv⟩
    let a (j : ℕ) := v.getD j false
    let v' := (List.range w.length).map a
    have hget (j : ℕ) (hj : j < 0 + w.length) : v'[j]? = some (a j) := by
      rw [List.getElem?_eq_getElem (by simp [v']; omega)]
      simp [v']
    refine ⟨a, ?_⟩
    rw [scan_eval w 0 false v' a hget]
    apply (evalIdx_iff w [] v' false (by simp [clauseSat_nil])).mpr
    intro c hc
    obtain ⟨j, b, hj, hb⟩ := hv c hc
    have hlen := length_le_of_mem_decodeAux w [] c hc
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    refine ⟨j, b, hj, ?_⟩
    rw [hget j (by simp at hlen ⊢; omega)]
    simp [a, List.getD_eq_getElem?_getD, hb]

/-! ### Polynomial-time emission -/

private abbrev ScanState := ℕ × Bool × Bool × List Record

private def readPair (p : ScanState × Bool) : ScanState :=
  if p.1.2.1 then
    (if p.1.2.2.1 || p.2 then p.1.1 + 1 else 0, false, false,
      p.1.2.2.2 ++ [(p.1.2.2.1, p.2, p.1.1)])
  else (p.1.1, true, p.2, p.1.2.2.2)

private theorem poly_readPair : PolyRaw readPair := by
  have hs : PolyRaw (fun p : ScanState × Bool => p.1.1) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hd : PolyRaw (fun p : ScanState × Bool => p.1.2) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hflag : PolyRaw (fun p : ScanState × Bool => p.1.2.1) :=
    PolyRaw.comp hd PolyRaw.fst
  have htail : PolyRaw (fun p : ScanState × Bool => p.1.2.2) :=
    PolyRaw.comp hd PolyRaw.snd
  have hbit : PolyRaw (fun p : ScanState × Bool => p.1.2.2.1) :=
    PolyRaw.comp htail PolyRaw.fst
  have hlist : PolyRaw (fun p : ScanState × Bool => p.1.2.2.2) :=
    PolyRaw.comp htail PolyRaw.snd
  exact PolyRaw.ite hflag
    (PolyRaw.pair
      (PolyRaw.ite (PolyRaw.boolOp (· || ·) hbit PolyRaw.snd) (PolyRaw.comp hs PolyRaw.succ)
        (PolyRaw.const 0))
      (PolyRaw.pair (PolyRaw.const false) (PolyRaw.pair (PolyRaw.const false)
        (PolyRaw.append hlist (PolyRaw.singleton
          (PolyRaw.pair hbit (PolyRaw.pair PolyRaw.snd hs)))))))
    (PolyRaw.pair hs (PolyRaw.pair (PolyRaw.const true) (PolyRaw.pair PolyRaw.snd hlist)))

private theorem readPair_bounds (s : ScanState) (b : Bool) :
    (encodeNat (readPair (s, b)).1).length ≤ (encodeNat s.1).length + 1 ∧
    (bitEncode (readPair (s, b)).2.2.2).length ≤
      (bitEncode s.2.2.2).length + (13 + 2 * (encodeNat s.1).length) := by
  have hs := length_succBits (encodeNat s.1)
  rw [succBits_encodeNat] at hs
  unfold readPair
  split
  · simp only [PolyRaw.encode_append, PolyRaw.encode_cons, PolyRaw.encode_nil, List.append_nil,
      PolyRaw.encode_pair, PolyRaw.encode_nat, PolyRaw.encode_bool, List.length_append,
      length_delimit, List.length_cons, List.length_nil]
    constructor
    · split
      · exact hs
      · change 0 ≤ _
        exact Nat.zero_le _
    · omega
  · simp

private theorem reading_bounds (w : List Bool) (s : ScanState) :
    let t := w.foldl (fun a b => readPair (a, b)) s
    (encodeNat t.1).length ≤ (encodeNat s.1).length + w.length ∧
    (bitEncode t.2.2.2).length ≤ (bitEncode s.2.2.2).length +
      w.length * (13 + 2 * ((encodeNat s.1).length + w.length)) := by
  induction w generalizing s with
  | nil => simp
  | cons b w ih =>
    let q := readPair (s, b)
    have hq := readPair_bounds s b
    have ht := ih q
    dsimp only at ht ⊢
    simp only [List.foldl_cons, List.length_cons]
    have hmono := Nat.mul_le_mul_left w.length
      (show 13 + 2 * ((encodeNat q.1).length + w.length) ≤
        13 + 2 * ((encodeNat s.1).length + (w.length + 1)) by dsimp [q]; omega)
    rw [Nat.succ_mul]
    dsimp only [q] at ht hmono
    exact ⟨by omega, by omega⟩

private theorem reading_polynomial_bound (s : ScanState) (w : List Bool) :
    (bitEncode (w.foldl (fun a b => readPair (a, b)) s)).length ≤
      (Polynomial.C 30 * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval
        (bitEncode (s, w)).length := by
  have hs (t : ScanState) : (bitEncode t).length =
      2 * (encodeNat t.1).length + 7 + (bitEncode t.2.2.2).length := by
    simp only [PolyRaw.encode_prod, PolyRaw.encode_nat, PolyRaw.encode_bool, List.length_append,
      length_delimit, List.length_cons, List.length_nil]
    omega
  have hl := PolyRaw.length_le_encode_list w
  have ht := reading_bounds w s
  dsimp only at ht
  rw [hs, PolyRaw.encode_pair, List.length_append, length_delimit, hs]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  let m := 2 * (2 * (encodeNat s.1).length + 7 + (bitEncode s.2.2.2).length) + 1 +
    (bitEncode w).length
  have hmul := Nat.mul_le_mul (show w.length ≤ m by dsimp [m]; omega)
    (show 13 + 2 * ((encodeNat s.1).length + w.length) ≤ 13 + 2 * m by dsimp [m]; omega)
  have hb : 2 * m + 7 + (m + m * (13 + 2 * m)) ≤ 30 * (m + 1) ^ 2 := by
    nlinarith
  apply le_trans _ hb
  have hm : (encodeNat s.1).length + w.length ≤ m ∧ (bitEncode s.2.2.2).length ≤ m := by
    dsimp [m]
    omega
  omega

private theorem records_fold (w : List Bool) (j : ℕ) (pre : List Record) :
    (w.foldl (fun a b => readPair (a, b)) (j, false, false, pre)).2.2.2 =
      pre ++ records w j := by
  induction w, j using records.induct generalizing pre with
  | case1 a b w j ih =>
    change (w.foldl (fun s d => readPair (s, d))
      (if a || b then j + 1 else 0, false, false, pre ++ [(a, b, j)])).2.2.2 = _
    rw [ih, records, List.append_assoc]
    rfl
  | case2 w j h =>
    rw [records.eq_2 w j h, List.append_nil]
    rcases w with _ | ⟨b, _ | ⟨c, w⟩⟩
    · rfl
    · rfl
    · exact (h b c w rfl).elim

private theorem poly_records : PolyRaw (fun w : List Bool => records w 0) := by
  have hf := PolyRaw.foldl poly_readPair _ reading_polynomial_bound
  have hs : PolyRaw (fun l : List Bool => (((0, false, false, []) : ScanState), l)) :=
    PolyRaw.pair (PolyRaw.const _) PolyRaw.id
  have ho : PolyRaw (fun a : ScanState => a.2.2.2) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.snd
  refine (PolyRaw.comp (PolyRaw.comp hs hf) ho).congr fun w => ?_
  simpa only [List.nil_append] using records_fold w 0 []

private def translateTile (p : Pos) (t : Pos × List ℕ) : Pos × List ℕ :=
  ((9 * p.1 + t.1.1, 9 * p.2 + t.1.2), t.2)

private theorem poly_translateTile :
    PolyRaw (fun z : Pos × (Pos × List ℕ) => translateTile z.1 z.2) := by
  obtain ⟨add, ha, hae⟩ := BinaryNatArith.natAdd_raw
  obtain ⟨mul, hm, hme⟩ := BinaryNatArith.natMul_raw
  have hadd : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := ⟨add, ha, hae⟩
  have hmul : PolyRaw (fun p : ℕ × ℕ => p.1 * p.2) := ⟨mul, hm, hme⟩
  have h9 := (PolyRaw.pair (PolyRaw.const 9) (PolyRaw.id (α := ℕ))).comp hmul
  have hp : PolyRaw (fun p : Pos × (Pos × List ℕ) => p.1) := PolyRaw.fst
  have hq : PolyRaw (fun p : Pos × (Pos × List ℕ) => p.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hx := PolyRaw.comp
    (PolyRaw.pair (PolyRaw.comp (PolyRaw.comp hp PolyRaw.fst) h9) (PolyRaw.comp hq PolyRaw.fst))
    hadd
  have hy := PolyRaw.comp
    (PolyRaw.pair (PolyRaw.comp (PolyRaw.comp hp PolyRaw.snd) h9) (PolyRaw.comp hq PolyRaw.snd))
    hadd
  have h := PolyRaw.pair (PolyRaw.pair hx hy)
    (PolyRaw.comp (PolyRaw.snd (α := Pos) (β := Pos × List ℕ)) PolyRaw.snd)
  exact h

private theorem poly_block (k : Kind) : PolyRaw (fun p : Pos => block p k) := by
  let tiles := (List.finRange 21).map fun i => (localPos i, palette k i)
  have h := PolyRaw.listMap (f := translateTile) (PolyRaw.const tiles) poly_translateTile
  refine h.congr fun p => ?_
  unfold tiles
  rw [List.map_map]
  rfl

private def emitCell (p : ((Record × ℕ) × ℕ)) : TantrixRotationPuzzleInstance :=
  let ((r, x), y) := p
  block (x + 1, y) (if y = 0 then scanKind r else if y = r.2.2 + 1 then 1 else 0)

private theorem poly_emitCell : PolyRaw emitCell := by
  have hr : PolyRaw (fun p : (Record × ℕ) × ℕ => p.1.1) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hx : PolyRaw (fun p : (Record × ℕ) × ℕ => p.1.2 + 1) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.succ
  have hy : PolyRaw (fun p : (Record × ℕ) × ℕ => p.2) := PolyRaw.snd
  have hpos := PolyRaw.pair hx hy
  have hout (k : Kind) : PolyRaw (fun p : (Record × ℕ) × ℕ => block (p.1.2 + 1, p.2) k) :=
    PolyRaw.comp hpos (poly_block k)
  have hb := PolyRaw.comp hr PolyRaw.fst
  have hc := PolyRaw.comp (PolyRaw.comp hr PolyRaw.snd) PolyRaw.fst
  have hj := PolyRaw.comp (PolyRaw.comp (PolyRaw.comp hr PolyRaw.snd) PolyRaw.snd) PolyRaw.succ
  have hzero := PolyRaw.comp (PolyRaw.pair hy (PolyRaw.const 0)) PolyRaw.natEq
  have heq := PolyRaw.comp (PolyRaw.pair hy hj) PolyRaw.natEq
  have h := PolyRaw.ite hzero (PolyRaw.ite hb (PolyRaw.ite hc (hout 4) (hout 3))
    (PolyRaw.ite hc (hout 2) (hout 5))) (PolyRaw.ite heq (hout 1) (hout 0))
  refine h.congr ?_
  rintro ⟨⟨⟨a, b, j⟩, x⟩, y⟩
  simp only [emitCell, scanKind, decide_eq_true_eq]
  split_ifs <;> rfl

private def column (w : List Bool) (r : Record × ℕ) : TantrixRotationPuzzleInstance :=
  (List.range (w.length + 1)).flatMap fun y => emitCell (r, y)

private def firstColumn (w : List Bool) : TantrixRotationPuzzleInstance :=
  (List.range (w.length + 1)).flatMap fun y => block (0, y) (if y = 0 then 6 else 0)

private theorem poly_rows : PolyRaw (fun w : List Bool => List.range (w.length + 1)) :=
  PolyRaw.range (PolyRaw.comp PolyRaw.length PolyRaw.succ) (Polynomial.X + 1) fun w => by
    simpa using PolyRaw.length_le_encode_list w

private theorem poly_firstColumn : PolyRaw firstColumn := by
  have hp : PolyRaw (fun p : List Bool × ℕ => ((0, p.2) : Pos)) :=
    PolyRaw.pair (PolyRaw.const 0) PolyRaw.snd
  have hzero : PolyRaw (fun p : List Bool × ℕ => decide (p.2 = 0)) :=
    PolyRaw.comp (PolyRaw.pair PolyRaw.snd (PolyRaw.const 0)) PolyRaw.natEq
  have h := PolyRaw.ite hzero (hp.comp (poly_block 6)) (hp.comp (poly_block 0))
  apply PolyRaw.listFlatMap (f := fun _ y => block (0, y) (if y = 0 then 6 else 0)) poly_rows
  refine h.congr fun p => ?_
  simp only [decide_eq_true_eq]
  split <;> rfl

private theorem poly_column : PolyRaw (fun p : List Bool × (Record × ℕ) => column p.1 p.2) := by
  have hy := (PolyRaw.fst (α := List Bool) (β := Record × ℕ)).comp poly_rows
  have hp := (PolyRaw.fst (α := List Bool × (Record × ℕ)) (β := ℕ)).comp PolyRaw.snd
  have hm := (PolyRaw.pair hp PolyRaw.snd).comp poly_emitCell
  have h := PolyRaw.listFlatMap (f := fun (p : List Bool × (Record × ℕ)) y =>
    emitCell (p.2, y)) hy hm
  exact h

private theorem puzzle_columns (w : List Bool) :
    puzzle w = firstColumn w ++ ((records w 0).zipIdx).flatMap (column w) := by
  let rs := records w 0
  have he : rs.zipIdx = (List.range rs.length).map (fun j =>
      (rs.getD j (false, true, 0), j)) := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      have hj' : j < rs.length := by simpa using hj
      simp [List.getElem_zipIdx, List.getElem?_eq_getElem hj']
  change ((List.range (rs.length + 1)).product (List.range (w.length + 1))).flatMap
    (fun p => block p (cell rs p)) = firstColumn w ++ rs.zipIdx.flatMap (column w)
  simp only [List.product, List.flatMap_assoc, List.flatMap_map]
  rw [he, List.range_succ_eq_map (n := rs.length), List.flatMap_cons]
  simp [List.flatMap_map, cell, emitCell, column, firstColumn]

private theorem poly_puzzle : PolyRaw puzzle := by
  have h := PolyRaw.listFlatMap (f := column) (poly_records.comp PolyRaw.zipIdx) poly_column
  exact (PolyRaw.append poly_firstColumn h).congr fun w => (puzzle_columns w).symm

private def reduction (w : List Bool) : List Bool := bitEncode (puzzle w)

private theorem reduction_poly : IsPolyTime reduction :=
  (PolyRaw.isPolyTime poly_puzzle).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem reduction_correct (w : List Bool) :
    denseSatDec w = tantrixRotationPuzzleDec (reduction w) := by
  simp only [reduction, tantrixRotationPuzzleDec, bitDecode_bitEncode, denseSatDec]
  exact decide_eq_decide.mpr
    ⟨fun h => ⟨puzzle_wellFormed w, (puzzle_correct w).mpr h⟩,
      fun h => (puzzle_correct w).mp h.2⟩

/-- **SAT reduces to TANTRIX ROTATION PUZZLE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Holzer and Holzer (2004); definitions as recalled by
Baumeister and Rothe (2009). -/
public theorem satDec_polyManyOneRed_tantrixRotationPuzzle :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec tantrixRotationPuzzleDec := by
  exact (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
      ⟨reduction, reduction_poly, reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle

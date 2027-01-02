/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BattleshipsDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.GetD
import Mathlib.Data.List.ProdSigma

/-!
# SAT reduces to BATTLESHIPS

The reduction uses only ships of length one and one further length, with water as the
only kind of given cell. The construction from three-colourability is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Battleships

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyDecode)
open Computability

private abbrev Bits := List Bool
private abbrev Mask := ℕ → ℕ → Bool

-- Each block has three vertex tests (each allows two colours) and three edge tests
-- (each allows one colour at either end). Missing edges impose no restriction.
-- The edge list of the canonical binary CSP gives polynomial-time access to the endpoints.
private def tests (x : Bits) (i j : ℕ) : Bool :=
  let es := afterFrame (reduceCsp x)
  let k := encodeNat (i / 6)
  let e := frameAt k es
  if decide (i % 6 < 3) then decide (j / 3 = i / 6) && !decide (j % 3 = i % 6)
  else !frameLt k es || (decide (j % 3 + 3 = i % 6) &&
    (decide (j / 3 = decodeNat (firstFrame e)) ||
     decide (j / 3 = decodeNat (firstFrame (afterFrame e)))))

private def Pass (n : ℕ) (p : Mask) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.range (3 * n) ∧ S.card = n ∧
    ∀ i < 6 * n, ∃ j < 3 * n, j ∉ S ∧ p i j = true

private theorem test_vertex (x : Bits) {i j : ℕ} (hi : i % 6 < 3) :
    tests x i j = true ↔ j / 3 = i / 6 ∧ j % 3 ≠ i % 6 := by
  simp [tests, hi]

private theorem test_edge {v i j : ℕ} {es : List (ℕ × ℕ)} (hi : 3 ≤ i % 6) :
    tests (encodeE v es) i j = true ↔
      ∀ h : i / 6 < es.length, j % 3 + 3 = i % 6 ∧
        (j / 3 = es[i / 6].1 ∨ j / 3 = es[i / 6].2) := by
  let ys := afterFrame (reduceCsp (encodeE v es))
  let ys' := es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2)
  have hd : bitDecode ys = some ys' := by
    unfold ys reduceCsp
    rw [decodeE_encodeE]
    exact (decode_pair_fields (bitDecode_bitEncode (cspOfGraph v es))).2
  have hl := frameLt_decode hd (encodeNat (i / 6))
  simp only [decode_encodeNat, ys', List.length_map] at hl
  simp only [tests, ite_eq_right (by simp [hi] : ¬decide (i % 6 < 3) = true)]
  change (!frameLt _ ys || _) = true ↔ _
  rw [hl]
  by_cases h : i / 6 < es.length
  · have hg := frameAt_decode hd (j := encodeNat (i / 6)) (by simpa [ys'] using h)
    simp only [decode_encodeNat, ys', List.getElem_map] at hg
    obtain ⟨h₁, ht⟩ := decode_pair_fields hg
    have h₂ := (decode_pair_fields ht).1
    change some (decodeNat _) = some _ at h₁ h₂
    simp [h, ← Option.some.inj h₁, ← Option.some.inj h₂, ys]
  · simp [h]

-- Blocking n positions with every test still passable is equivalent to a colouring.
-- The input length bounds both the vertex and the edge count, so padding is harmless.
private theorem pass_iff {v : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < v ∧ e.2 < v ∧ e.1 ≠ e.2) :
    Pass ((encodeE v es).length + 1) (tests (encodeE v es)) ↔
      (edgeGraph v es).Colorable 3 := by
  let n := (encodeE v es).length + 1
  have hev : es.length ≤ (edgeBits es).length := by
    clear hb
    induction es with
    | nil => simp
    | cons e l ih => unfold edgeBits at *; simp only [List.flatMap_cons, List.length_append,
        List.length_cons, List.length_replicate] at *; omega
  have hv : v ≤ n := by simp only [n, encodeE_eq, List.length_append, List.length_replicate]; omega
  have he : es.length ≤ n := by simp only [n, encodeE_eq, List.length_append,
    List.length_replicate, List.length_cons]; omega
  rw [colorable_iff_exists_colProper hb]
  constructor
  · rintro ⟨S, hs, hc, hit⟩
    have hin : Set.InjOn (fun j => j / 3) (S : Set ℕ) := by
      intro j hj k hk h
      change j / 3 = k / 3 at h
      have hj' : j < 3 * n := Finset.mem_range.mp (hs hj)
      by_contra hne
      let a := 3 - j % 3 - k % 3
      have ha : a < 3 := by unfold a; omega
      obtain ⟨l, _, hl, ht⟩ := hit (6 * (j / 3) + a) (by change _ < 6 * n; omega)
      obtain ⟨h₁, h₂⟩ := (test_vertex _ (by omega)).mp ht
      have : l = j ∨ l = k := by unfold a at *; omega
      exact hl (this.elim (fun e => e.symm ▸ hj) (fun e => e.symm ▸ hk))
    have hall : S.image (fun j => j / 3) = Finset.range n := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
        have : j < 3 * n := Finset.mem_range.mp (hs hj)
        exact Finset.mem_range.mpr (by omega)
      · rw [Finset.card_image_of_injOn hin, hc, Finset.card_range]
    have cover (u : ℕ) (hu : u < n) : ∃ a : Fin 3, 3 * u + a.val ∈ S := by
      obtain ⟨j, hj, h⟩ := Finset.mem_image.mp (hall.symm ▸ Finset.mem_range.mpr hu :
        u ∈ S.image (fun j => j / 3))
      exact ⟨⟨j % 3, by omega⟩, by rwa [show 3 * u + (⟨j % 3, by omega⟩ : Fin 3).val = j by
        simp only; omega]⟩
    classical
    let f (u : ℕ) : Fin 3 := if hu : u < n then (cover u hu).choose else 0
    have hf (u : ℕ) (hu : u < v) : 3 * u + (f u).val ∈ S := by
      simp only [f, dite_eq_left (hu.trans_le hv)]
      exact (cover u (hu.trans_le hv)).choose_spec
    refine ⟨f, ?_⟩
    intro e hm heq
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
    obtain ⟨h₁, h₂, -⟩ := hb _ (List.getElem_mem hk)
    let i := 6 * k + (f es[k].1).val + 3
    obtain ⟨j, _, hj, ht⟩ := hit i (by change i < 6 * n; unfold i; omega)
    have hi : i / 6 = k := by unfold i; omega
    have hh := (test_edge (by unfold i; omega)).mp ht (by omega)
    simp only [hi] at hh
    apply hj
    rcases hh with ⟨ha, hu | hu⟩
    · exact (show 3 * es[k].1 + (f es[k].1).val = j by unfold i at ha; omega) ▸ hf _ h₁
    · have hj : 3 * es[k].2 + (f es[k].2).val = j := by
        unfold i at ha; rw [heq] at ha; omega
      exact hj ▸ hf _ h₂
  · rintro ⟨f, hf⟩
    let g (u : ℕ) := 3 * u + (f u).val
    refine ⟨(Finset.range n).image g, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
      have := Finset.mem_range.mp hu
      exact Finset.mem_range.mpr (by change g u < 3 * n; unfold g; omega)
    · rw [Finset.card_image_of_injective _ (show Function.Injective g from by
        intro a b h; unfold g at h; omega), Finset.card_range]
    · intro i hi
      change i < 6 * n at hi
      have free (u a : ℕ) (hu : u < n) (ha : a < 3) (hn : a ≠ (f u).val) :
          3 * u + a ∉ (Finset.range n).image g := by
        intro h
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
        unfold g at hk
        obtain rfl : k = u := by omega
        omega
      by_cases ha : i % 6 < 3
      · let u := i / 6
        obtain ⟨a, ha', h₁, h₂⟩ : ∃ a < 3, a ≠ (f u).val ∧ a ≠ i % 6 := by
          by_cases h : (f u).val = 0 ∨ i % 6 = 0
          · by_cases h' : (f u).val = 1 ∨ i % 6 = 1
            · exact ⟨2, by omega⟩
            · exact ⟨1, by omega⟩
          · exact ⟨0, by omega⟩
        refine ⟨3 * u + a, by change _ < 3 * n; unfold u; omega,
          free u a (by unfold u; omega) ha' h₁, (test_vertex _ ha).mpr ?_⟩
        unfold u; omega
      · by_cases hk : i / 6 < es.length
        · let e := es[i / 6]
          obtain ⟨h₁, h₂, -⟩ := hb _ (List.getElem_mem hk)
          obtain ⟨u, hu, he', hn⟩ : ∃ u < n, (u = e.1 ∨ u = e.2) ∧ i % 6 - 3 ≠ (f u).val := by
            by_cases h : i % 6 - 3 = (f e.1).val
            · refine ⟨e.2, h₂.trans_le hv, Or.inr rfl, fun h' => ?_⟩
              exact hf _ (List.getElem_mem hk) (Fin.ext (h.symm.trans h'))
            · exact ⟨e.1, h₁.trans_le hv, Or.inl rfl, h⟩
          refine ⟨3 * u + (i % 6 - 3), by change _ < 3 * n; omega,
            free u _ hu (by omega) hn, (test_edge (by omega)).mpr ?_⟩
          intro _
          unfold e at he'; omega
        · let a := ((f 0).val + 1) % 3
          exact ⟨3 * 0 + a, by change _ < 3 * n; unfold a; omega,
            free 0 a (by omega) (by unfold a; omega) (by unfold a; omega),
            (test_edge (by omega)).mpr fun h => (hk h).elim⟩

-- Column 3j is for a long ship; the next column is for witnesses, then a gap.
-- The top and bottom berths of length 12n start in rows 0 and 12n+1 respectively.
private def rows (n r : ℕ) : ℕ :=
  if r < 12 * n then n + r % 2
  else if r = 12 * n then 0
  else if r ≤ 24 * n then 2 * n
  else if r % 2 = 0 then 3 * n - 1 else 0

private def cols (n c : ℕ) : ℕ :=
  if c % 3 = 0 then 12 * n else if c % 3 = 1 then 6 * n else 0

private def fleetAt (n k : ℕ) : ℕ :=
  if k = 0 then 6 * n * (3 * n) else if k + 1 = 12 * n then 3 * n else 0

private def clear (n : ℕ) (p : Mask) (r c : ℕ) : Bool :=
  if decide (c % 3 = 0) then decide (r ≤ 24 * n) && !decide (r = 12 * n)
  else decide (c % 3 = 1) &&
    ((decide (r < 12 * n) && decide (r % 2 = 1) && p (r / 2) (c / 3)) ||
     (decide (24 * n < r) && decide (r % 2 = 0)))

private def waters (n : ℕ) (p : Mask) :=
  (((List.range (36 * n + 2)).product (List.range (9 * n))).filter fun q =>
    !clear n p q.1 q.2).map fun q => (q, false)

private def board (n : ℕ) (p : Mask) : BattleshipsInstance :=
  ((List.range (36 * n + 2)).map (rows n), (List.range (9 * n)).map (cols n),
   (List.range (12 * n)).map (fleetAt n), waters n p)

private theorem mem_waters {n : ℕ} {p : Mask} {r c : ℕ} {b : Bool} :
    ((r, c), b) ∈ waters n p ↔
      r < 36 * n + 2 ∧ c < 9 * n ∧ clear n p r c = false ∧ b = false := by
  simp [waters, and_assoc]

private theorem wellFormed (n : ℕ) (p : Mask) : WellFormed (board n p) := by
  constructor
  · rintro ⟨⟨r, c⟩, b⟩ h
    obtain ⟨hr, hc, -⟩ := mem_waters.mp h
    simpa [board] using And.intro hr hc
  · simp only [board, waters, List.map_map, Function.comp_def]
    apply List.Nodup.map_on (by intros; assumption)
    exact (List.nodup_range.product List.nodup_range).filter _

-- Constructing a placement. For each test i, dot (i,j) is in the test row if it
-- witnesses the test and in the corresponding filler row otherwise. Each witness
-- column therefore has exactly one singleton per test.
private def berth (n : ℕ) (S : Finset ℕ) (j : ℕ) := if j ∈ S then 0 else 12 * n + 1

private def runShip (n : ℕ) (S : Finset ℕ) (j : ℕ) : Ship :=
  ((berth n S j, 3 * j), true, 12 * n)

private def level (n : ℕ) (f : ℕ → ℕ) (i j : ℕ) :=
  if f i = j then 2 * i + 1 else 24 * n + 2 + 2 * i

private def dot (n : ℕ) (f : ℕ → ℕ) (q : ℕ × ℕ) : Ship :=
  ((level n f q.1 q.2, 3 * q.2 + 1), false, 1)

private def ships (n : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) : List Ship :=
  (List.range (3 * n)).map (runShip n S) ++
    ((List.range (6 * n)).product (List.range (3 * n))).map (dot n f)

private theorem mem_ships {n : ℕ} {S : Finset ℕ} {f : ℕ → ℕ} {s : Ship} :
    s ∈ ships n S f ↔ (∃ j < 3 * n, runShip n S j = s) ∨
      ∃ i < 6 * n, ∃ j < 3 * n, dot n f (i, j) = s := by
  simp [ships, and_assoc, ← exists_and_left]

private theorem near_level {n i j k : ℕ} {f : ℕ → ℕ} (hi : i < 6 * n) (hk : k < 6 * n)
    (h : level n f i j ≤ level n f k j + 1) (h' : level n f k j ≤ level n f i j + 1) : i = k := by
  unfold level at *; split_ifs at * <;> omega

private theorem ships_nodup (n : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) : (ships n S f).Nodup := by
  rw [ships, List.nodup_append']
  refine ⟨List.nodup_range.map (by intro j k h; simp [runShip] at h; omega), ?_, ?_⟩
  · apply List.Nodup.map_on _ (List.nodup_range.product List.nodup_range)
    rintro ⟨i, j⟩ h ⟨k, l⟩ h' he
    simp only [List.mem_product, List.mem_range] at h h'
    simp only [dot, Prod.mk.injEq] at he
    obtain rfl : j = l := by omega
    have : i = k := near_level (f := f) (j := j) h.1 h'.1 (by omega) (by omega)
    rw [this]
  · intro s h h'
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨q, _, hq⟩ := List.mem_map.mp h'
    simp [dot, runShip] at hq

private theorem run_cells {n j r c : ℕ} {S : Finset ℕ} :
    (r, c) ∈ shipCells (runShip n S j) ↔ c = 3 * j ∧
      ((j ∈ S ∧ r < 12 * n) ∨ (j ∉ S ∧ 12 * n < r ∧ r ≤ 24 * n)) := by
  simp only [shipCells, runShip, Set.mem_ofPred_eq, ↓reduceIte, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, rfl, rfl⟩
    unfold berth; split <;> simp_all; omega
  · rintro ⟨rfl, ⟨h, hr⟩ | ⟨h, hr, hr'⟩⟩
    · exact ⟨r, hr, by simp [berth, h]⟩
    · refine ⟨r - (12 * n + 1), by omega, ?_⟩
      simp [berth, h]; omega

private theorem dot_cells {n i j r c : ℕ} {f : ℕ → ℕ} :
    (r, c) ∈ shipCells (dot n f (i, j)) ↔ c = 3 * j + 1 ∧ r = level n f i j := by
  simp [shipCells, dot, and_comm]

private theorem occupied_iff {n r c : ℕ} {S : Finset ℕ} {f : ℕ → ℕ} :
    Occupied (ships n S f) (r, c) ↔
      (∃ j < 3 * n, c = 3 * j ∧ ((j ∈ S ∧ r < 12 * n) ∨
        (j ∉ S ∧ 12 * n < r ∧ r ≤ 24 * n))) ∨
      ∃ i < 6 * n, ∃ j < 3 * n, c = 3 * j + 1 ∧ r = level n f i j := by
  constructor
  · rintro ⟨s, hs, h⟩
    rcases mem_ships.mp hs with ⟨j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
    · exact Or.inl ⟨j, hj, run_cells.mp h⟩
    · exact Or.inr ⟨i, hi, j, hj, dot_cells.mp h⟩
  · rintro (⟨j, hj, h⟩ | ⟨i, hi, j, hj, h⟩)
    · exact ⟨_, mem_ships.mpr (.inl ⟨j, hj, rfl⟩), run_cells.mpr h⟩
    · exact ⟨_, mem_ships.mpr (.inr ⟨i, hi, j, hj, rfl⟩), dot_cells.mpr h⟩

private def Pick (n : ℕ) (p : Mask) (S : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i < 6 * n, f i < 3 * n ∧ f i ∉ S ∧ p i (f i) = true

private theorem legal {n r c : ℕ} {S : Finset ℕ} {f : ℕ → ℕ} {p : Mask}
    (hf : Pick n p S f) (h : Occupied (ships n S f) (r, c)) :
    r < 36 * n + 2 ∧ c < 9 * n ∧ clear n p r c = true := by
  rcases occupied_iff.mp h with ⟨j, hj, rfl, h⟩ | ⟨i, hi, j, hj, rfl, rfl⟩
  · refine ⟨by omega, by omega, ?_⟩
    simp [clear]; omega
  · unfold level
    split
    · rename_i he
      have hp := (hf i hi).2.2
      rw [he] at hp
      refine ⟨by omega, by omega, ?_⟩
      simp [clear, show (3 * j + 1) % 3 = 1 by omega, show 2 * i + 1 < 12 * n by omega,
        show (2 * i + 1) / 2 = i by omega, show (3 * j + 1) / 3 = j by omega, hp]
    · refine ⟨by omega, by omega, ?_⟩
      simp [clear, show (3 * j + 1) % 3 = 1 by omega,
        show 24 * n < 24 * n + 2 + 2 * i by omega, show (24 * n + 2 + 2 * i) % 2 = 0 by omega]

private theorem apart_mixed {n j i k r t : ℕ} {S : Finset ℕ} {f : ℕ → ℕ} {p : Mask}
    (hf : Pick n p S f) (hi : i < 6 * n)
    (h : (j ∈ S ∧ r < 12 * n) ∨ (j ∉ S ∧ 12 * n < r ∧ r ≤ 24 * n))
    (ht : t = level n f i k) : ¬Near (r, 3 * j) (t, 3 * k + 1) := by
  intro he
  simp only [Near] at he
  obtain rfl : k = j := by omega
  have := (hf i hi).2.1
  unfold level at ht
  split at ht
  · rename_i hfj
    rw [hfj] at this
    rcases h with h | h
    · exact this h.1
    · omega
  · omega

private theorem apart {n : ℕ} {p : Mask} {S : Finset ℕ} {f : ℕ → ℕ}
    (hf : Pick n p S f) (a b : Fin (ships n S f).length) (hne : a ≠ b) :
    ∀ x ∈ shipCells (ships n S f)[a], ∀ y ∈ shipCells (ships n S f)[b], ¬ Near x y := by
  have hne' : (ships n S f)[a] ≠ (ships n S f)[b] :=
    fun e => hne (Fin.ext ((ships_nodup ..).getElem_inj_iff.mp e))
  have ha := List.getElem_mem (l := ships n S f) a.isLt
  have hb := List.getElem_mem (l := ships n S f) b.isLt
  rintro ⟨r, c⟩ h₁ ⟨t, d⟩ h₂ h
  generalize (ships n S f)[a] = s at hne' h₁ ha
  generalize (ships n S f)[b] = u at hne' h₂ hb
  rcases mem_ships.mp ha with ⟨j, _, rfl⟩ | ⟨i, hi, j, _, rfl⟩ <;>
    rcases mem_ships.mp hb with ⟨l, _, rfl⟩ | ⟨k, hk, l, _, rfl⟩
  · obtain ⟨rfl, _⟩ := run_cells.mp h₁
    obtain ⟨rfl, _⟩ := run_cells.mp h₂
    simp only [Near] at h
    exact hne' (by rw [show j = l by omega])
  · obtain ⟨rfl, ha⟩ := run_cells.mp h₁
    obtain ⟨rfl, hb⟩ := dot_cells.mp h₂
    exact apart_mixed hf hk ha hb h
  · obtain ⟨rfl, ha⟩ := dot_cells.mp h₁
    obtain ⟨rfl, hb⟩ := run_cells.mp h₂
    exact apart_mixed hf hi hb ha ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
  · obtain ⟨rfl, rfl⟩ := dot_cells.mp h₁
    obtain ⟨rfl, rfl⟩ := dot_cells.mp h₂
    simp only [Near] at h
    obtain rfl : j = l := by omega
    exact hne' (by rw [near_level hi hk h.1 h.2.1])

private theorem fleet_get (n k : ℕ) (hn : 0 < n) :
    ((List.range (12 * n)).map (fleetAt n)).getD k 0 = fleetAt n k := by
  by_cases hk : k < 12 * n
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp [fleetAt, show k ≠ 0 by omega, show k + 1 ≠ 12 * n by omega]

private theorem fleet_count {n : ℕ} (hn : 0 < n) (S : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (ships n S f).countP (fun s => s.2.2 = k + 1) = fleetAt n k := by
  rw [ships, List.countP_append, List.countP_map, List.countP_map]
  change (List.range (3 * n)).countP (fun _ => decide (12 * n = k + 1)) +
    ((List.range (6 * n)) ×ˢ (List.range (3 * n))).countP (fun _ => decide (1 = k + 1)) = _
  unfold fleetAt
  by_cases hk : k = 0
  · subst k
    rw [List.countP_eq_zero.mpr (by simp [show 12 * n ≠ 1 by omega]),
      List.countP_eq_length.mpr (by simp)]
    simp only [↓reduceIte, zero_add]
    rw [List.length_product, List.length_range, List.length_range]
  · by_cases h : k + 1 = 12 * n
    · rw [List.countP_eq_length.mpr (by simp [h]), List.countP_eq_zero.mpr (by simp; omega)]
      simp [hk, h]
    · rw [List.countP_eq_zero.mpr (by intro _ _ heq; simp only [decide_eq_true_eq] at heq; omega),
        List.countP_eq_zero.mpr (by intro _ _ heq; simp only [decide_eq_true_eq] at heq; omega)]
      simp [hk, h]

private def rails (n : ℕ) (S : Finset ℕ) (r : ℕ) : Finset ℕ :=
  if r < 12 * n then S else if 12 * n < r ∧ r ≤ 24 * n then Finset.range (3 * n) \ S else ∅

private def spots (n : ℕ) (f : ℕ → ℕ) (r : ℕ) : Finset ℕ :=
  if r < 12 * n ∧ r % 2 = 1 then {f (r / 2)}
  else if 24 * n < r ∧ r % 2 = 0 then (Finset.range (3 * n)).erase (f ((r - (24 * n + 2)) / 2))
  else ∅

private theorem mem_rails {n j r : ℕ} {S : Finset ℕ} (hs : S ⊆ Finset.range (3 * n)) :
    j ∈ rails n S r ↔ j < 3 * n ∧ ((j ∈ S ∧ r < 12 * n) ∨
        (j ∉ S ∧ 12 * n < r ∧ r ≤ 24 * n)) := by
  have hj (h : j ∈ S) := Finset.mem_range.mp (hs h)
  unfold rails
  split_ifs <;> simp_all; grind

private theorem mem_spots {n j r : ℕ} {p : Mask} {S : Finset ℕ} {f : ℕ → ℕ}
    (hf : Pick n p S f) (hr : r < 36 * n + 2) :
    j ∈ spots n f r ↔ j < 3 * n ∧ ∃ i < 6 * n, r = level n f i j := by
  constructor
  · unfold spots
    split_ifs with h h'
    · simp only [Finset.mem_singleton]
      rintro rfl
      exact ⟨(hf _ (show r / 2 < 6 * n by omega)).1, r / 2, by omega, by simp [level]; omega⟩
    · intro hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
      exact ⟨Finset.mem_range.mp hj, (r - (24 * n + 2)) / 2, by omega,
        by rw [level, ite_eq_right (Ne.symm hne)]; omega⟩
    · simp
  · rintro ⟨hj, i, hi, rfl⟩
    unfold level
    split
    · rename_i he
      rw [spots, ite_eq_left (by omega), Finset.mem_singleton, show (2 * i + 1)/2 = i by omega, he]
    · rename_i he
      rw [spots, ite_eq_right (by omega), ite_eq_left (by omega), Finset.mem_erase,
        show (24 * n + 2 + 2 * i - (24 * n + 2))/2 = i by omega]
      exact ⟨Ne.symm he, Finset.mem_range.mpr hj⟩

private theorem row_total {n r : ℕ} {p : Mask} {S : Finset ℕ} {f : ℕ → ℕ}
    (hs : S ⊆ Finset.range (3 * n)) (hc : S.card = n) (hf : Pick n p S f) (hr : r < 36 * n + 2) :
    {c | c < 9 * n ∧ Occupied (ships n S f) (r, c)}.ncard = rows n r := by
  let A := (rails n S r).image (fun j => 3 * j)
  let B := (spots n f r).image (fun j => 3 * j + 1)
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro c h h'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h'
    omega
  have eq : {c | c < 9 * n ∧ Occupied (ships n S f) (r, c)} = (↑(A ∪ B) : Set ℕ) := by
    ext c
    simp only [A, B, Finset.mem_coe, Finset.mem_union, Finset.mem_image, mem_rails hs,
      mem_spots hf hr, Set.mem_ofPred_eq, occupied_iff]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl, h⟩ | ⟨i, hi, j, hj, rfl, h⟩⟩
      · exact .inl ⟨j, ⟨hj, h⟩, rfl⟩
      · exact .inr ⟨j, ⟨hj, i, hi, h⟩, rfl⟩
    · rintro (⟨j, ⟨hj, h⟩, rfl⟩ | ⟨j, ⟨hj, i, hi, h⟩, rfl⟩)
      · exact ⟨by omega, .inl ⟨j, hj, rfl, h⟩⟩
      · exact ⟨by omega, .inr ⟨i, hi, j, hj, rfl, h⟩⟩
  rw [eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hd]
  unfold A B
  rw [Finset.card_image_of_injective _ (by intro a b h; dsimp only at h; omega),
    Finset.card_image_of_injective _ (by intro a b h; dsimp only at h; omega)]
  have he (h : 24 * n < r) (h' : r % 2 = 0) : f ((r - (24 * n + 2)) / 2) ∈ Finset.range (3 * n) :=
    Finset.mem_range.mpr (hf ((r - (24 * n + 2)) / 2) (by omega)).1
  unfold rails spots rows
  split_ifs <;> simp only [Finset.card_empty, Finset.card_singleton, hc,
    Finset.card_sdiff_of_subset hs, Finset.card_range] <;> first
    | omega
    | rw [Finset.card_erase_of_mem (he (by omega) (by omega)), Finset.card_range, zero_add]

private theorem col_total {n c : ℕ} {p : Mask} {S : Finset ℕ} {f : ℕ → ℕ}
    (hf : Pick n p S f) (hc : c < 9 * n) :
    {r | r < 36 * n + 2 ∧ Occupied (ships n S f) (r, c)}.ncard = cols n c := by
  let j := c / 3
  have hj : j < 3 * n := by unfold j; omega
  unfold cols
  split_ifs with h h'
  · rw [show c = 3 * j by unfold j; omega]
    apply Set.ncard_eq_of_bijective (fun t _ => berth n S j + t)
    · rintro r ⟨_, ho⟩
      rcases occupied_iff.mp ho with ⟨k, _, hk, hh⟩ | ⟨i, _, k, _, hk, _⟩
      · obtain rfl : k = j := by omega
        refine ⟨r - berth n S j, ?_, ?_⟩ <;> unfold berth <;> split <;> grind
      · omega
    · intro t ht
      have ho : Occupied (ships n S f) (berth n S j + t, 3 * j) :=
        ⟨_, mem_ships.mpr (.inl ⟨j, hj, rfl⟩), ⟨t, ht, rfl⟩⟩
      exact ⟨(legal hf ho).1, ho⟩
    · intros; omega
  · have he : c = 3 * j + 1 := by unfold j; omega
    rw [he]
    apply Set.ncard_eq_of_bijective (fun i _ => level n f i j)
    · rintro r ⟨_, ho⟩
      rcases occupied_iff.mp ho with ⟨k, _, hk, _⟩ | ⟨i, hi, k, _, hk, hl⟩
      · omega
      · obtain rfl : k = j := by omega
        exact ⟨i, hi, hl.symm⟩
    · intro i hi
      have ho : Occupied (ships n S f) (level n f i j, 3 * j + 1) :=
        occupied_iff.mpr (.inr ⟨i, hi, j, hj, rfl, rfl⟩)
      exact ⟨(legal hf ho).1, ho⟩
    · intro i k hi hk heq
      exact near_level (f := f) (j := j) hi hk (by omega) (by omega)
  · suffices {r | r < 36 * n + 2 ∧ Occupied (ships n S f) (r, c)} = ∅ by rw [this, Set.ncard_empty]
    apply Set.eq_empty_of_forall_notMem
    rintro r ⟨_, ho⟩
    rcases occupied_iff.mp ho with ⟨k, _, hk, _⟩ | ⟨i, _, k, _, hk, _⟩ <;> omega

private theorem tab_get (g : ℕ → ℕ) (m : ℕ) (j : Fin ((List.range m).map g).length) :
    ((List.range m).map g)[j] = g j.val := by
  change ((List.range m).map g)[j.val] = _
  rw [List.getElem_map, List.getElem_range]

private theorem place {n : ℕ} {p : Mask} (hn : 0 < n) (h : Pass n p) :
    BattleshipsFeasible (board n p) := by
  obtain ⟨S, hs, hc, h⟩ := h
  let f (i : ℕ) := if hi : i < 6 * n then (h i hi).choose else 0
  have hf : Pick n p S f := by
    intro i hi
    simp only [f, dite_eq_left hi]
    exact (h i hi).choose_spec
  refine ⟨ships n S f, ?_, ?_, ?_, apart hf, ?_, ?_⟩
  · intro k
    exact (fleet_count hn S f k).trans (fleet_get n k hn).symm
  · intro s hs'
    constructor
    · rcases mem_ships.mp hs' with ⟨j, _, rfl⟩ | ⟨i, _, j, _, rfl⟩ <;> simp [runShip, dot, hn]
    · rintro ⟨r, c⟩ hq
      obtain ⟨hr, hc', -⟩ := legal hf (show Occupied (ships n S f) (r, c) from ⟨s, hs', hq⟩)
      simpa [board] using And.intro hr hc'
  · rintro ⟨⟨r, c⟩, b⟩ hq
    obtain ⟨_, _, ha, rfl⟩ := mem_waters.mp hq
    exact ⟨fun ho => ha.symm.trans (legal hf ho).2.2, by simp⟩
  · intro r
    apply Eq.trans _ (tab_get (rows n) _ r).symm
    simpa [board] using row_total hs hc hf (show r.val < 36 * n + 2 by simpa [board] using r.isLt)
  · intro c
    apply Eq.trans _ (tab_get (cols n) _ c).symm
    simpa [board] using col_total hf (show c.val < 9 * n by simpa [board] using c.isLt)

-- Reading back a placement. Each long ship fills the column tally on its own.
-- Distinct long ships therefore use distinct columns, exhausting the 3n berths.
private def ValidCells (n : ℕ) (p : Mask) (P : List Ship) :=
  ∀ r c, Occupied P (r, c) → r < 36 * n + 2 ∧ c < 9 * n ∧ clear n p r c = true

private def Spaced (P : List Ship) :=
  ∀ a b : Fin P.length, a ≠ b → ∀ x ∈ shipCells P[a], ∀ y ∈ shipCells P[b], ¬ Near x y

private def Tall (n : ℕ) (P : List Ship) :=
  ∀ c < 9 * n, {r | r < 36 * n + 2 ∧ Occupied P (r, c)}.ncard = cols n c

private theorem same_ship {P : List Ship} (h : Spaced P) {s t : Ship} (hs : s ∈ P) (ht : t ∈ P)
    {x y : ℕ × ℕ} (hx : x ∈ shipCells s) (hy : y ∈ shipCells t) (hne : Near x y) : s = t := by
  obtain ⟨a, rfl⟩ := List.mem_iff_get.mp hs
  obtain ⟨b, rfl⟩ := List.mem_iff_get.mp ht
  by_cases he : a = b
  · rw [he]
  exact (h a b he x hx y hy hne).elim

private theorem start_mem {s : Ship} (hs : 0 < s.2.2) : s.1 ∈ shipCells s := by
  exact ⟨0, hs, by simp⟩

private theorem long_shape {n : ℕ} {P : List Ship} {p : Mask} (hn : 0 < n)
    (hv : ValidCells n p P) {s : Ship} (hs : s ∈ P) (hl : s.2.2 = 12 * n) :
    s.2.1 = true ∧ s.1.2 < 9 * n ∧ s.1.2 % 3 = 0 ∧ (s.1.1 = 0 ∨ s.1.1 = 12 * n + 1) := by
  obtain ⟨⟨r, c⟩, b, l⟩ := s
  change l = 12 * n at hl
  subst l
  cases b with
  | false =>
    have := (hv r (c + (12 * n - 1)) ⟨_, hs, 12 * n - 1, by change _ < 12 * n; omega, rfl⟩).2.1
    omega
  | true =>
    have ht (t : ℕ) (ht : t < 12 * n) := hv (r + t) c ⟨_, hs, t, ht, rfl⟩
    obtain ⟨_, hc, h₀⟩ := ht 0 (by omega)
    have h₁ := (ht 1 (by omega)).2.2
    have h₂ := (ht (12 * n - 1) (by omega)).2.2
    have hm : c % 3 = 0 := by
      by_contra h
      simp [clear, h] at h₀ h₁
      grind
    simp only [clear, hm, decide_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at h₀ h₂
    refine ⟨rfl, hc, hm, ?_⟩
    change r = 0 ∨ r = 12 * n + 1
    by_contra! h
    have h₃ := (ht (12 * n - r) (by omega)).2.2
    simp [clear, hm] at h₃
    omega

private theorem long_cell {s : Ship} (hv : s.2.1 = true) {r : ℕ} :
    (r, s.1.2) ∈ shipCells s ↔ s.1.1 ≤ r ∧ r < s.1.1 + s.2.2 := by
  simp only [shipCells, Set.mem_ofPred_eq, hv, ↓reduceIte, Prod.mk.injEq, and_true]
  exact ⟨by rintro ⟨t, ht, rfl⟩; omega, fun _ => ⟨r - s.1.1, by omega, by omega⟩⟩

private theorem full_column {n : ℕ} {p : Mask} {P : List Ship} (hn : 0 < n)
    (hv : ValidCells n p P) (hc : Tall n P) {s : Ship} (hs : s ∈ P) (hl : s.2.2 = 12 * n)
    {r : ℕ} (ho : Occupied P (r, s.1.2)) : (r, s.1.2) ∈ shipCells s := by
  obtain ⟨hb, hc', hm, -⟩ := long_shape hn hv hs hl
  let A := {t | (t, s.1.2) ∈ shipCells s}
  let B := {t | t < 36 * n + 2 ∧ Occupied P (t, s.1.2)}
  have hA : A.ncard = 12 * n := by
    apply Set.ncard_eq_of_bijective (fun t _ => s.1.1 + t)
    · intro t ht
      obtain ⟨h₁, h₂⟩ := (long_cell hb).mp ht
      exact ⟨t - s.1.1, by omega, by omega⟩
    · intro t ht
      exact (long_cell hb).mpr (by omega)
    · intros; omega
  have hB : B.ncard = 12 * n := by simpa [cols, hm] using hc _ hc'
  have hsub : A ⊆ B := by
    intro t ht
    have ho' : Occupied P (t, s.1.2) := ⟨s, hs, ht⟩
    exact ⟨(hv _ _ ho').1, ho'⟩
  have hAB := Set.eq_of_subset_of_ncard_le hsub (hB.trans hA.symm).le
    (Set.finite_of_ncard_pos (by omega))
  change r ∈ A
  rw [hAB]
  exact ⟨(hv _ _ ho).1, ho⟩

private theorem all_berths {n : ℕ} {p : Mask} {P : List Ship} (hn : 0 < n)
    (hv : ValidCells n p P) (hc : Tall n P) (hd : Spaced P) (hp : ∀ s ∈ P, 0 < s.2.2)
    (hf : P.countP (fun s => s.2.2 = 12 * n) = 3 * n) (j : ℕ) (hj : j < 3 * n) :
    ∃ s ∈ P, s.2.2 = 12 * n ∧ s.1.2 = 3 * j := by
  let L := P.filter (fun s => s.2.2 = 12 * n)
  have hnP : P.Nodup := by
    apply List.nodup_iff_injective_get.mpr
    intro a b he
    by_contra h
    have hx := start_mem (hp _ (List.get_mem P a))
    have hy := hx
    rw [he] at hy
    exact hd a b h _ hx _ hy (by rw [he]; simp [Near])
  have memL (s : Ship) : s ∈ L ↔ s ∈ P ∧ s.2.2 = 12 * n := by simp [L]
  let g (s : Ship) := s.1.2 / 3
  have hin : Set.InjOn g (L.toFinset : Set Ship) := by
    intro a ha b hb he
    obtain ⟨ha, la⟩ := (memL a).mp (List.mem_toFinset.mp ha)
    obtain ⟨hb, lb⟩ := (memL b).mp (List.mem_toFinset.mp hb)
    have ma := (long_shape hn hv ha la).2.2.1
    have mb := (long_shape hn hv hb lb).2.2.1
    have e : a.1.2 = b.1.2 := by unfold g at he; omega
    have ho : Occupied P (b.1.1, a.1.2) := by rw [e]; exact ⟨_, hb, start_mem (hp _ hb)⟩
    exact same_ship hd ha hb (full_column hn hv hc ha la ho) (start_mem (hp _ hb))
      (by simp [Near, e])
  have eq : L.toFinset.image g = Finset.range (3 * n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hs, hl⟩ := (memL s).mp (List.mem_toFinset.mp hs)
      have := (long_shape hn hv hs hl).2.1
      exact Finset.mem_range.mpr (by unfold g; omega)
    · rw [Finset.card_image_of_injOn hin, List.toFinset_card_of_nodup (hnP.filter _),
        Finset.card_range]
      exact (List.countP_eq_length_filter.symm.trans hf).ge
  obtain ⟨s, hs, he⟩ := Finset.mem_image.mp (eq.symm ▸ Finset.mem_range.mpr hj :
    j ∈ L.toFinset.image g)
  obtain ⟨hs, hl⟩ := (memL s).mp (List.mem_toFinset.mp hs)
  have := (long_shape hn hv hs hl).2.2.1
  exact ⟨s, hs, hl, by unfold g at he; omega⟩

private theorem top_rail {n : ℕ} {p : Mask} {P : List Ship} (hn : 0 < n)
    (hv : ValidCells n p P) (hc : Tall n P) (hd : Spaced P) (hp : ∀ s ∈ P, 0 < s.2.2)
    (hf : P.countP (fun s => s.2.2 = 12 * n) = 3 * n) (j : ℕ) (hj : j < 3 * n)
    (r : ℕ) (hr : r < 12 * n) :
    (Occupied P (r, 3 * j) ↔ Occupied P (0, 3 * j)) ∧
      (Occupied P (r, 3 * j + 1) → ¬Occupied P (0, 3 * j)) := by
  obtain ⟨s, hs, hl, he⟩ := all_berths hn hv hc hd hp hf j hj
  obtain ⟨hb, _, _, hpos⟩ := long_shape hn hv hs hl
  have iff (t : ℕ) (ht : t < 12 * n) : Occupied P (t, 3 * j) ↔ s.1.1 = 0 := by
    rw [← he]
    exact ⟨fun ho => by
      have := (long_cell hb).mp (full_column hn hv hc hs hl ho)
      omega, fun h => ⟨s, hs, (long_cell hb).mpr (by omega)⟩⟩
  have h := (iff r hr).trans (iff 0 (by omega)).symm
  refine ⟨h, ?_⟩
  rintro ⟨t, ht, htc⟩ ho
  have hcell := full_column hn hv hc hs hl (show Occupied P (r, s.1.2) by rw [he]; exact h.mpr ho)
  obtain rfl := same_ship hd hs ht hcell htc (by simp [Near, he]; omega)
  obtain ⟨u, _, hu⟩ := htc
  simp [hb, he] at hu

private theorem extract {n : ℕ} {p : Mask} (hn : 0 < n) (h : BattleshipsFeasible (board n p)) :
    Pass n p := by
  classical
  obtain ⟨P, hf, hp, hw, hd, hr, hc⟩ := h
  have hv : ValidCells n p P := by
    rintro r c ⟨s, hs, hq⟩
    have hb : r < 36 * n + 2 ∧ c < 9 * n := by simpa [board] using (hp s hs).2 _ hq
    refine ⟨hb.1, hb.2, ?_⟩
    cases h : clear n p r c with
    | true => rfl
    | false => exact (hw ((r, c), false) (mem_waters.mpr ⟨hb.1, hb.2, h, rfl⟩)).mp ⟨s, hs, hq⟩
  have hc' : Tall n P := by
    intro c he
    let k : Fin (board n p).2.1.length := ⟨c, by simpa [board] using he⟩
    simpa [board, k] using (hc k).trans (tab_get (cols n) _ k)
  have hr' (r : ℕ) (he : r < 36 * n + 2) :
      {c | c < 9 * n ∧ Occupied P (r, c)}.ncard = rows n r := by
    let k : Fin (board n p).1.length := ⟨r, by simpa [board] using he⟩
    simpa [board, k] using (hr k).trans (tab_get (rows n) _ k)
  have hlong : P.countP (fun s => s.2.2 = 12 * n) = 3 * n := by
    have h := (hf (12 * n - 1)).trans (fleet_get n _ hn)
    simpa [fleetAt, show 12 * n - 1 ≠ 0 by omega, show 12 * n - 1 + 1 = 12 * n by omega] using h
  have htop := top_rail hn hv hc' hd (fun s h => (hp s h).1) hlong
  let S := (Finset.range (3 * n)).filter fun j => Occupied P (0, 3 * j)
  let A := S.image (fun j => 3 * j)
  have eq : {c | c < 9 * n ∧ Occupied P (0, c)} = (A : Set ℕ) := by
    ext c
    simp only [A, S, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, ho⟩
      have he := (hv _ _ ho).2.2
      have hm : c % 3 = 0 := by by_contra hh; simp [clear, hh] at he
      have e : 3 * (c / 3) = c := by omega
      exact ⟨c / 3, ⟨by omega, by rwa [e]⟩, e⟩
    · rintro ⟨j, ⟨hj, ho⟩, rfl⟩
      exact ⟨by omega, ho⟩
  have hcard : A.card = n := by
    have h := hr' 0 (by omega)
    rw [eq, Set.ncard_coe_finset] at h
    simpa [rows, hn] using h
  refine ⟨S, Finset.filter_subset _ _, ?_, ?_⟩
  · unfold A at hcard
    rwa [Finset.card_image_of_injective _ (by intro a b he; dsimp only at he; omega)] at hcard
  · intro i hi
    let r := 2 * i + 1
    have hr₀ : r < 12 * n := by unfold r; omega
    have hrow : {c | c < 9 * n ∧ Occupied P (r, c)}.ncard = n + 1 := by
      rw [hr' r (by omega), rows, ite_eq_left hr₀, show r % 2 = 1 by unfold r; omega]
    have hnsub : ¬{c | c < 9 * n ∧ Occupied P (r, c)} ⊆ (A : Set ℕ) := by
      intro hh
      have := Set.ncard_le_ncard hh
      rw [hrow, Set.ncard_coe_finset, hcard] at this
      omega
    obtain ⟨c, ⟨hc₀, ho⟩, ha⟩ := Set.not_subset.mp hnsub
    have hj : c / 3 < 3 * n := by omega
    have ht := htop _ hj r hr₀
    have hm : c % 3 ≠ 0 := by
      intro h
      have he : 3 * (c / 3) = c := by omega
      exact ha (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hj, ht.1.mp (by rwa [he])⟩, he⟩)
    have he := (hv _ _ ho).2.2
    simp only [clear, hm, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at he
    obtain ⟨hm', ⟨_, h⟩ | h⟩ := he
    · refine ⟨c / 3, hj, ?_, by rwa [show r / 2 = i by unfold r; omega] at h⟩
      intro ha'
      exact ht.2 (by rwa [show 3 * (c / 3) + 1 = c by omega]) (Finset.mem_filter.mp ha').2
    · omega

private def emit (x : Bits) := bitEncode (board (x.length + 1) (tests x))

-- Polynomial-time emission. Counts are computed in unary and written in binary.
private theorem pcSub {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun x => a x - b x) := by
  have h := polyCountIterate polyTail (by simp) hb (show IsPolyTime _ from ha)
  simpa only [List.tail_iterate, List.length_drop, List.length_replicate] using PolyCount.length h

private theorem pcDiv {a : Bits → ℕ} (ha : PolyCount a) (d : ℕ) (hd : 0 < d) :
    PolyCount (fun x => a x / d) := by
  let f (x : Bits) (i : ℕ) : Bits := if decide ((i + 1) * d ≤ a x) then [false] else []
  have h : IsPolyTime fun x => (List.range (a x)).flatMap (f x) := by
    apply polyFlatMapRange ha
    have hp : PolyCount (fun x => a (afterFrame x)) := polyAfterFrame.comp ha
    have hs := (PolyCount.length polyFirstFrame).add (PolyCount.const 1)
    exact polyIte ((hs.mul (PolyCount.const d)).le hp)
      (polyConst _) (polyConst _)
  have hl (x : Bits) (m : ℕ) : ((List.range m).flatMap (f x)).length = min m (a x / d) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp only [List.flatMap_singleton, f, decide_eq_true_eq, ← Nat.le_div_iff_mul_le hd]
      split <;> simp only [List.length_cons, List.length_nil] <;> omega
  have e (x : Bits) := (hl x (a x)).trans (min_eq_right (Nat.div_le_self _ _))
  simpa only [e] using PolyCount.length h

private theorem pcMod {a : Bits → ℕ} (ha : PolyCount a) (d : ℕ) (hd : 0 < d) :
    PolyCount (fun x => a x % d) := by
  simpa only [Nat.mod_eq_sub_mul_div] using pcSub ha ((PolyCount.const d).mul (pcDiv ha d hd))

private theorem pcLt {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime (fun x => decide (a x < b x)) := by
  simpa only [MetaMathlibExt.BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using
    polyNatLt ha.binary hb.binary

private theorem pcIf {p : Bits → Prop} [DecidablePred p] {a b : Bits → ℕ}
    (hp : IsPolyTime fun x => decide (p x)) (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun x => if p x then a x else b x) := by
  unfold PolyCount at *
  convert polyIte hp ha hb using 2 with x
  by_cases h : p x <;> simp [h]

private theorem polyTests {x : Bits → Bits} {i j : Bits → ℕ} (hx : IsPolyTime x)
    (hi : PolyCount i) (hj : PolyCount j) :
    IsPolyTime fun s => tests (x s) (i s) (j s) := by
  have u := pcDiv hi 6 (by decide)
  have v := pcDiv hj 3 (by decide)
  have a := pcMod hi 6 (by decide)
  have b := pcMod hj 3 (by decide)
  have es := (hx.comp isPolyTime_reduceCsp).comp polyAfterFrame
  have e := polyFrameAt u.binary es
  have eq {z : Bits → Bits} (hz : IsPolyTime z) :
      IsPolyTime fun s => decide (j s / 3 = decodeNat (z s)) := by
    simpa only [MetaMathlibExt.BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using
      polyNatEq v.binary hz
  exact polyIteB (pcLt a (PolyCount.const 3))
    (IsPolyTime.combine Bool.and (v.eq u) (polyNotB (b.eq a)))
    (IsPolyTime.combine Bool.or (polyNotB (polyFrameLt u.binary es))
      (IsPolyTime.combine Bool.and ((b.add (PolyCount.const 3)).eq a)
        (IsPolyTime.combine Bool.or (eq (e.comp polyFirstFrame))
          (eq ((e.comp polyAfterFrame).comp polyFirstFrame)))))

private theorem polyClear {x : Bits → Bits} {r c : Bits → ℕ} (hx : IsPolyTime x)
    (hr : PolyCount r) (hc : PolyCount c) :
    IsPolyTime fun s => clear ((x s).length + 1) (tests (x s)) (r s) (c s) := by
  have n := (PolyCount.length hx).add (PolyCount.const 1)
  have a := pcMod hc 3 (by decide)
  have b := pcMod hr 2 (by decide)
  have l := (PolyCount.const 12).mul n
  have m := (PolyCount.const 24).mul n
  exact polyIteB (a.eq (PolyCount.const 0))
    (IsPolyTime.combine Bool.and (hr.le m) (polyNotB (hr.eq l)))
    (IsPolyTime.combine Bool.and (a.eq (PolyCount.const 1)) (IsPolyTime.combine Bool.or
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and (pcLt hr l) (b.eq (PolyCount.const 1)))
        (polyTests hx (pcDiv hr 2 (by decide)) (pcDiv hc 3 (by decide))))
      (IsPolyTime.combine Bool.and (pcLt m hr) (b.eq (PolyCount.const 0)))))

open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private theorem polyMapRange {n : Bits → ℕ} {f : Bits → ℕ → ℕ} (hn : PolyCount n)
    (hf : PolyCount fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => bitEncode ((List.range (n x)).map (f x)) := by
  simp only [bitEncode_eq_flatMap, List.flatMap_map]
  exact polyFlatMapRange (f := fun x i => delimit (bitEncode (f x i))) hn
    (hf.binary.comp polyDelimit)

private def waterCode (x : Bits) (r c : ℕ) : Bits :=
  if !clear (x.length + 1) (tests x) r c then delimit (bitEncode ((r, c), false)) else []

private theorem waterEncoding (x : Bits) :
    bitEncode (waters (x.length + 1) (tests x)) =
      (List.range (36 * (x.length + 1) + 2)).flatMap fun r =>
        (List.range (9 * (x.length + 1))).flatMap (waterCode x r) := by
  unfold waters
  rw [bitEncode_eq_flatMap, List.flatMap_map]
  have h (l : List (ℕ × ℕ)) :
      (l.filter fun q => !clear (x.length + 1) (tests x) q.1 q.2).flatMap
        (fun q => delimit (bitEncode (q, false))) = l.flatMap fun q => waterCode x q.1 q.2 := by
    induction l with
    | nil => rfl
    | cons q l ih =>
      cases he : clear (x.length + 1) (tests x) q.1 q.2 <;> simp [he, ih, waterCode]
  rw [h]
  simp [List.product, List.flatMap_assoc, List.flatMap_map]

private theorem polyWaters :
    IsPolyTime fun x : Bits => bitEncode (waters (x.length + 1) (tests x)) := by
  simp only [waterEncoding]
  have idp : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  apply polyFlatMapRange (f := fun x r => (List.range (9 * (x.length + 1))).flatMap (waterCode x r))
    (((PolyCount.const 36).mul ((PolyCount.length idp).add (.const 1))).add (.const 2))
  apply polyFlatMapRange (f := fun s c => waterCode (afterFrame s) (firstFrame s).length c)
    ((PolyCount.const 9).mul ((PolyCount.length polyAfterFrame).add (PolyCount.const 1)))
  have hr := PolyCount.length (polyAfterFrame.comp polyFirstFrame)
  have hc := PolyCount.length polyFirstFrame
  exact polyIte (polyNotB (polyClear (polyAfterFrame.comp polyAfterFrame) hr hc))
    ((polyPack (polyPack hr.binary hc.binary) (polyConst [false])).comp polyDelimit) (polyConst [])

private theorem polyEmit : IsPolyTime emit := by
  have idp : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  have n := (PolyCount.length idp).add (PolyCount.const 1)
  have m := (PolyCount.length polyAfterFrame).add (PolyCount.const 1)
  have r := PolyCount.length polyFirstFrame
  have l := (PolyCount.const 12).mul m
  have a := pcMod r 2 (by decide)
  have b := pcMod r 3 (by decide)
  have hr := polyMapRange (f := fun x => rows (x.length + 1))
    (((PolyCount.const 36).mul n).add (PolyCount.const 2))
    (pcIf (pcLt r l) (m.add a) (pcIf (r.eq l) (PolyCount.const 0)
      (pcIf (r.le ((PolyCount.const 24).mul m)) ((PolyCount.const 2).mul m)
        (pcIf (a.eq (.const 0)) (pcSub ((PolyCount.const 3).mul m) (.const 1)) (.const 0)))))
  have hc := polyMapRange (f := fun x => cols (x.length + 1)) ((PolyCount.const 9).mul n)
    (pcIf (b.eq (.const 0)) l (pcIf (b.eq (.const 1)) ((PolyCount.const 6).mul m) (.const 0)))
  have hf := polyMapRange (f := fun x => fleetAt (x.length + 1)) ((PolyCount.const 12).mul n)
    (pcIf (r.eq (PolyCount.const 0)) (((PolyCount.const 6).mul m).mul ((PolyCount.const 3).mul m))
      (pcIf ((r.add (PolyCount.const 1)).eq l) ((PolyCount.const 3).mul m) (PolyCount.const 0)))
  exact polyPack hr (polyPack hc (polyPack hf polyWaters))

private theorem correct (x : Bits) :
    Cslib.CookLevin.satDec x = battleshipsDec (emit (reduceCol x)) := by
  obtain ⟨v, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hv : ∀ e ∈ es, e.1 < v ∧ e.2 < v := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, he]
  apply Bool.eq_iff_iff.mpr
  simp only [col3Dec_encodeE_eq_true, true_and, emit, battleshipsDec, bitDecode_bitEncode,
    decide_eq_true_eq, wellFormed]
  rw [and_iff_right hv]
  exact (pass_iff hb).symm.trans ⟨place (Nat.succ_pos _), extract (Nat.succ_pos _)⟩

/-- **SAT reduces to BATTLESHIPS.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Sevenster (2004) (abstract). -/
public theorem satDec_polyManyOneRed_battleships :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec battleshipsDec :=
  ⟨emit ∘ reduceCol, isPolyTime_reduceCol.comp polyEmit, correct⟩

end MetaMathlibExt.Complexity.NPComplete.Battleships

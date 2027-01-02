/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.Switches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circular instances from a port permutation

Let the singular genome consist of one-gene circles, and let the duplicated genome have no telomeres
and join odd ports to even ones. Then every component of a resolution and the duplicated genome is a
cycle, so twice the score at cutoff `.finite m` is twice the number of components with at most
`2 (m + 1)` ports. A bijection from the odd to the even ports of `n` switches gives such a
duplicated genome, and with the genome of one-gene circles a well-formed circular instance.
-/

@[expose] public section

namespace Cslib.Bioinformatics.SigmaKDoubleDistance.Internal

open SimpleGraph Finset
open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
  (IsCycleComponent IsOddPathComponent)

variable {n : ℕ} {D : SimpleGraph (Fin (2 * (2 * n)))}

private theorem isCycleComponent_all {σ : Fin n → Bool} (hD : Alternating D)
    (C : (loopRes σ ⊔ D).ConnectedComponent) : IsCycleComponent (loopRes σ) D C :=
  fun v _ => ⟨⟨_, loopRes_adj_rp σ v⟩, _, dp_adj hD v⟩

private theorem natCard_comp {σ : Fin n → Bool} (C : (loopRes σ ⊔ D).ConnectedComponent) :
    Nat.card {v // (loopRes σ ⊔ D).connectedComponentMk v = C} = (compSet σ D C).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- **Twice the score is twice the number of short components**, against a duplicated genome with no
telomeres that joins odd to even extremities. -/
private theorem twiceScore_loopRes (σ : Fin n → Bool) (hD : Alternating D) (r : ℕ) :
    twiceScore (.finite r) (loopRes σ) D =
      2 * Nat.card {C : (loopRes σ ⊔ D).ConnectedComponent // Short σ D r C} := by
  unfold twiceScore
  simp only
  have h₁ : Nat.card {K : (loopRes σ ⊔ D).ConnectedComponent //
      IsOddPathComponent (loopRes σ) D K ∧ (Cutoff.finite r).allowsPath
        (Nat.card {v // (loopRes σ ⊔ D).connectedComponentMk v = K} - 1)} = 0 := by
    rw [Nat.card_eq_zero]
    left
    exact ⟨fun ⟨K, hK, _⟩ => hK.1 (isCycleComponent_all hD K)⟩
  rw [h₁, Nat.add_zero]
  congr 1
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun K => ?_
  simp only [Cutoff.allowsCycle, Short, natCard_comp]
  exact ⟨fun h => h.2, fun h => ⟨isCycleComponent_all hD K, h⟩⟩

/-- The singular list that joins the two ends of each of `n` genes. -/
def loopList (n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun q => (2 * q, 2 * q + 1)

private theorem mem_loopList {n a b : ℕ} :
    (a, b) ∈ loopList n ↔ a % 2 = 0 ∧ b = a + 1 ∧ a / 2 < n := by
  simp only [loopList, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    omega
  · rintro ⟨h₁, rfl, h₃⟩
    exact ⟨a / 2, h₃, by omega, by omega⟩

/-- The state of each switch under a choice on the singular adjacencies. -/
def stateOf {N : ℕ} (c : Resolution N) (q : Fin N) : Bool :=
  c s(⟨2 * q.val, by omega⟩, ⟨2 * q.val + 1, by omega⟩)

/-- If the singular list joins the two ends of each gene, the resolution for a choice `c` joins the
ports of each switch according to its state. -/
theorem resolved_loop (i : InstanceData) (hi : i.2.1 = loopList (familyCount i))
    (c : Resolution (familyCount i)) :
    resolved (singular i) c = loopRes (stateOf c) := by
  ext u v
  simp only [resolved, loopRes_adj, singular, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, hi,
    mem_loopList, forgetCopy, forgetCopyIndex, ne_eq, Fin.ext_iff]
  constructor
  · rintro ⟨⟨hne, h⟩, hc⟩
    have hq : u.val / 4 = v.val / 4 := by omega
    have hs : u.val % 2 ≠ v.val % 2 := by omega
    refine ⟨hq, hs, ?_⟩
    rw [hc]
    unfold stateOf sq
    congr 1
    rcases Nat.lt_or_ge (u.val % 2) 1 with h' | h'
    · apply Sym2.eq_iff.mpr; left; constructor <;> apply Fin.ext <;> simp <;> omega
    · apply Sym2.eq_iff.mpr; right; constructor <;> apply Fin.ext <;> simp <;> omega
  · rintro ⟨hq, hs, hc⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [hc]
    unfold stateOf sq
    congr 1
    rcases Nat.lt_or_ge (u.val % 2) 1 with h' | h'
    · apply Sym2.eq_iff.mpr; left; constructor <;> apply Fin.ext <;> simp <;> omega
    · apply Sym2.eq_iff.mpr; right; constructor <;> apply Fin.ext <;> simp <;> omega

/-- Every assignment of states to switches comes from a choice on the singular adjacencies. -/
theorem exists_resolution {N : ℕ} (σ : Fin N → Bool) : ∃ c : Resolution N, stateOf c = σ := by
  refine ⟨Sym2.lift ⟨fun a b => σ ⟨min a.val b.val / 2, by omega⟩, fun a b => by
    simp [min_comm]⟩, ?_⟩
  funext q
  simp [stateOf]

/-- **The least cost against a genome of one-gene circles.** Take an instance whose singular list
joins the two ends of each gene and whose duplicated genome has no telomeres and joins odd to even
extremities. Let a potential and a finite family of polygons satisfy the conditions of
`short_le_packing`. Then some resolution costs at most `b` at cutoff `.finite m` exactly when some
polygons `F` of the family that share no odd port have `4 n - 2 |F| ≤ b`, where `n` is the number of
families. -/
theorem cost_iff (i : InstanceData) (hi : i.2.1 = loopList (familyCount i))
    (hD : Alternating (duplicated i)) (m : ℕ) (φ : Fin (familyCount i) → ℤ)
    (k : Fin (2 * (2 * familyCount i)) → ℕ)
    (hφ : ∀ x : Fin (2 * (2 * familyCount i)), x.val % 2 = 1 →
      φ (sq (dp hD x)) = φ (sq x) + 1 - (m + 1 : ℕ) * k x)
    {ι : Type} [Finite ι] (polys : ι → Polygon m (familyCount i))
    (hvalid : ∀ j, (polys j).Valid hD k)
    (hdet : ∀ j, (polys j).Back hD k ∨ (0 < m ∧ (polys j).Fwd k))
    (hwrap : ∀ x : Fin (2 * (2 * familyCount i)), x.val % 2 = 1 → k x = 1 →
      ∃ j, (polys j).out (Fin.last m) = x) (b : ℤ) :
    (∃ c, resolutionCost (.finite m) i c ≤ b) ↔
      ∃ F : Finset ι, NoSharedPort polys F ∧ 4 * (familyCount i : ℤ) - 2 * F.card ≤ b := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨F, hF, hle⟩ := short_le_packing hD φ k hφ polys hvalid hdet hwrap (stateOf c)
    refine ⟨F, hF, ?_⟩
    unfold resolutionCost at hc
    rw [resolved_loop i hi c, twiceScore_loopRes _ hD] at hc
    push_cast at hc
    linarith [(Nat.cast_le (α := ℤ)).mpr hle]
  · rintro ⟨F, hF, hb⟩
    obtain ⟨σ, hlow⟩ := packing_le_short hD k polys hvalid F hF
    obtain ⟨c, hc⟩ := exists_resolution σ
    refine ⟨c, ?_⟩
    unfold resolutionCost
    rw [resolved_loop i hi c, hc, twiceScore_loopRes _ hD]
    push_cast
    linarith [(Nat.cast_le (α := ℤ)).mpr hlow]

/-! ### Lists of pairs -/

/-- The pairs of `a q c` and `b q c` for `q < n` and `c < 2`, smaller number first. -/
def pairList (n : ℕ) (a b : ℕ → ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun q => [0, 1].map fun c => (min (a q c) (b q c), max (a q c) (b q c))

/-- The entries of `pairList n a b`. -/
theorem mem_pairList {n : ℕ} {a b : ℕ → ℕ → ℕ} {e : ℕ × ℕ} :
    e ∈ pairList n a b ↔ ∃ q < n, ∃ c < 2, e = (min (a q c) (b q c), max (a q c) (b q c)) := by
  simp only [pairList, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨q, hq, c, hc, h⟩
    exact ⟨q, hq, c, by rcases hc with rfl | rfl <;> omega, h.symm⟩
  · rintro ⟨q, hq, c, hc, h⟩
    exact ⟨q, hq, c, by omega, h.symm⟩

/-- If `a q c ≠ b q c` for `q < n` and `c < 2`, two numbers below `N` are adjacent in the graph of
`pairList n a b` exactly when they are `a q c` and `b q c` for some `q < n` and `c < 2`, in either
order. -/
theorem pairList_adj {n N : ℕ} {a b : ℕ → ℕ → ℕ} (hab : ∀ q c, q < n → c < 2 → a q c ≠ b q c)
    (x y : Fin N) : (Cslib.Complexity.Karp.edgeGraph N (pairList n a b)).Adj x y ↔
      ∃ q < n, ∃ c < 2, (x.val = a q c ∧ y.val = b q c) ∨ (y.val = a q c ∧ x.val = b q c) := by
  simp only [Cslib.Complexity.Karp.edgeGraph, fromRel_adj, ne_eq, Fin.ext_iff, mem_pairList,
    Prod.mk.injEq]
  constructor
  · rintro ⟨-, ⟨q, hq, c, hc, h1, h2⟩ | ⟨q, hq, c, hc, h1, h2⟩⟩ <;>
      refine ⟨q, hq, c, hc, ?_⟩ <;>
      rcases le_total (a q c) (b q c) with h | h <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h] at h1 h2
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h2, h1⟩
    · exact .inr ⟨h1, h2⟩
    · exact .inl ⟨h2, h1⟩
  · rintro ⟨q, hq, c, hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> have hne := hab q c hq hc
    · refine ⟨by omega, ?_⟩
      rcases le_total (a q c) (b q c) with h | h
      · exact .inl ⟨q, hq, c, hc, by rw [min_eq_left h, h1], by rw [max_eq_right h, h2]⟩
      · exact .inr ⟨q, hq, c, hc, by rw [min_eq_right h, h2], by rw [max_eq_left h, h1]⟩
    · refine ⟨by omega, ?_⟩
      rcases le_total (a q c) (b q c) with h | h
      · exact .inr ⟨q, hq, c, hc, by rw [min_eq_left h, h1], by rw [max_eq_right h, h2]⟩
      · exact .inl ⟨q, hq, c, hc, by rw [min_eq_right h, h2], by rw [max_eq_left h, h1]⟩

/-- If the numbers `a q c` have one parity, the numbers `b q c` the other, and `a` is injective on
the pairs with `c < 2`, then the pairs in `pairList n a b` are distinct. -/
theorem nodup_pairList {n p : ℕ} {a b : ℕ → ℕ → ℕ} (ha : ∀ q c, a q c % 2 = p)
    (hb : ∀ q c, b q c % 2 ≠ p)
    (hinj : ∀ q c q' c', c < 2 → c' < 2 → a q c = a q' c' → q = q' ∧ c = c') :
    (pairList n a b).Nodup := by
  have key (q c q' c' : ℕ) (h : (min (a q c) (b q c), max (a q c) (b q c)) =
      (min (a q' c') (b q' c'), max (a q' c') (b q' c'))) : a q c = a q' c' := by
    have := ha q c; have := hb q c; have := ha q' c'; have := hb q' c'
    simp only [Prod.mk.injEq] at h
    omega
  unfold pairList
  rw [List.nodup_flatMap]
  refine ⟨fun q _ => ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_false_eq_true, List.nodup_nil, and_true]
    intro h
    exact absurd (hinj _ _ _ _ (by omega) (by omega) (key _ _ _ _ h)).2 (by omega)
  · refine List.Pairwise.imp_of_mem (R := fun q q' => q ≠ q') ?_ List.nodup_range
    intro q q' _ _ hqq
    rw [Function.onFun, List.disjoint_left]
    intro e he he'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    obtain ⟨c', hc', h⟩ := List.mem_map.mp he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hc'
    exact hqq (hinj _ _ _ _ (by omega) (by omega) (key _ _ _ _ h)).1.symm

/-! ### Instances from a port permutation -/

/-- The duplicated extremity of the odd port `(q, c)`. -/
def oddIdx (q c : ℕ) : ℕ := 4 * q + 2 * c + 1

/-- The duplicated extremity of the even port `(q, c)`. -/
def evenIdx (q c : ℕ) : ℕ := 4 * q + 2 * c

/-- The duplicated adjacency list of a map `nx` from odd ports to even ports, each pair written
smaller extremity first. -/
def portList (n : ℕ) (nx : ℕ → ℕ → ℕ × ℕ) : List (ℕ × ℕ) :=
  pairList n oddIdx fun q c => evenIdx (nx q c).1 (nx q c).2

/-- The circular instance of a map `nx` from the odd to the even ports of `n` switches. -/
def portInstance (n : ℕ) (nx : ℕ → ℕ → ℕ × ℕ) : InstanceData :=
  (List.replicate n true, loopList n, portList n nx)

/-- `nx` is a bijection from the odd to the even ports of `n` switches, with inverse `pv`. -/
structure PortPerm (n : ℕ) (nx pv : ℕ → ℕ → ℕ × ℕ) : Prop where
  /-- `nx` maps ports to ports. -/
  lt : ∀ q c, q < n → c < 2 → (nx q c).1 < n ∧ (nx q c).2 < 2
  /-- `pv` maps ports to ports. -/
  lt' : ∀ q c, q < n → c < 2 → (pv q c).1 < n ∧ (pv q c).2 < 2
  /-- `pv` undoes `nx`. -/
  left : ∀ q c, q < n → c < 2 → pv (nx q c).1 (nx q c).2 = (q, c)
  /-- `nx` undoes `pv`. -/
  right : ∀ q c, q < n → c < 2 → nx (pv q c).1 (pv q c).2 = (q, c)

/-- The circular instance of a map on `n` switches has `n` families. -/
theorem familyCount_portInstance (n : ℕ) (nx : ℕ → ℕ → ℕ × ℕ) :
    familyCount (portInstance n nx) = n := by
  simp [familyCount, portInstance]

section Instance

variable {n : ℕ} {nx pv : ℕ → ℕ → ℕ × ℕ}

local notation "I" => portInstance n nx

/-- The switch of an extremity of the circular instance is less than `n`. -/
theorem div_four_lt {x : Fin (2 * (2 * familyCount (portInstance n nx)))} : x.val / 4 < n := by
  have := x.isLt
  have := familyCount_portInstance n nx
  omega

/-- Two duplicated extremities are adjacent exactly when, for some `q < n` and `c < 2`, one of them
is the odd port `(q, c)` and the other one the even port `nx q c`. -/
theorem dup_adj_iff (x y : Fin (2 * (2 * familyCount I))) : (duplicated I).Adj x y ↔
    ∃ q < n, ∃ c < 2, (x.val = oddIdx q c ∧ y.val = evenIdx (nx q c).1 (nx q c).2) ∨
      (y.val = oddIdx q c ∧ x.val = evenIdx (nx q c).1 (nx q c).2) :=
  pairList_adj (fun q c _ _ => by unfold oddIdx evenIdx; omega) x y

private theorem dup_adj_odd (x y : Fin (2 * (2 * familyCount I))) (hx : x.val % 2 = 1) :
    (duplicated I).Adj x y ↔
      y.val = evenIdx (nx (x.val / 4) (x.val / 2 % 2)).1 (nx (x.val / 4) (x.val / 2 % 2)).2 := by
  rw [dup_adj_iff]
  constructor
  · rintro ⟨q, hq, c, hc, ⟨h1, h2⟩ | ⟨-, h2⟩⟩
    · unfold oddIdx at h1
      rw [show x.val / 4 = q by omega, show x.val / 2 % 2 = c by omega]; exact h2
    · unfold evenIdx at h2; omega
  · exact fun h => ⟨_, div_four_lt, _, Nat.mod_lt _ (by omega), .inl ⟨by unfold oddIdx; omega, h⟩⟩

private theorem dup_adj_even (hP : PortPerm n nx pv) (x y : Fin (2 * (2 * familyCount I)))
    (hx : x.val % 2 = 0) : (duplicated I).Adj x y ↔
      y.val = oddIdx (pv (x.val / 4) (x.val / 2 % 2)).1 (pv (x.val / 4) (x.val / 2 % 2)).2 := by
  have hq : x.val / 4 < n := div_four_lt
  have hc : x.val / 2 % 2 < 2 := Nat.mod_lt _ (by omega)
  rw [dup_adj_iff]
  constructor
  · rintro ⟨q, hq', c, hc', ⟨h1, -⟩ | ⟨h1, h2⟩⟩
    · unfold oddIdx at h1; omega
    · have hlt := hP.lt q c hq' hc'
      unfold evenIdx at h2
      have h3 := hP.left q c hq' hc'
      rw [show (nx q c).1 = x.val / 4 by omega, show (nx q c).2 = x.val / 2 % 2 by omega] at h3
      rw [h3, h1]
  · intro h
    obtain ⟨h1, h2⟩ := hP.lt' _ _ hq hc
    refine ⟨_, h1, _, h2, .inr ⟨h, ?_⟩⟩
    rw [hP.right _ _ hq hc]; unfold evenIdx; omega

/-- The duplicated genome of a port permutation has no telomeres and joins odd to even
extremities. -/
theorem alternating_portInstance (hP : PortPerm n nx pv) : Alternating (duplicated I) where
  genome := by
    intro v x y hx hy
    apply Fin.ext
    rcases Nat.mod_two_eq_zero_or_one v.val with h | h
    · rw [(dup_adj_even hP v x h).mp hx, (dup_adj_even hP v y h).mp hy]
    · rw [(dup_adj_odd v x h).mp hx, (dup_adj_odd v y h).mp hy]
  cover := by
    intro x
    have hq : x.val / 4 < n := div_four_lt
    have hc : x.val / 2 % 2 < 2 := Nat.mod_lt _ (by omega)
    have hlt := familyCount_portInstance n nx
    rcases Nat.mod_two_eq_zero_or_one x.val with h | h
    · obtain ⟨h1, h2⟩ := hP.lt' _ _ hq hc
      exact ⟨⟨oddIdx (pv (x.val / 4) (x.val / 2 % 2)).1 (pv (x.val / 4) (x.val / 2 % 2)).2,
        by unfold oddIdx; omega⟩, (dup_adj_even hP x _ h).mpr rfl⟩
    · obtain ⟨h1, h2⟩ := hP.lt _ _ hq hc
      exact ⟨⟨evenIdx (nx (x.val / 4) (x.val / 2 % 2)).1 (nx (x.val / 4) (x.val / 2 % 2)).2,
        by unfold evenIdx; omega⟩, (dup_adj_odd x _ h).mpr rfl⟩
  sides := by
    intro x y h
    rcases Nat.mod_two_eq_zero_or_one x.val with hx | hx
    · have := (dup_adj_even hP x y hx).mp h; unfold oddIdx at this; omega
    · have := (dup_adj_odd x y hx).mp h; unfold evenIdx at this; omega

/-- The partner of the odd port `(q, c)` in the duplicated genome is the even port `nx q c`. -/
theorem dp_odd (hP : PortPerm n nx pv) (x : Fin (2 * (2 * familyCount I))) (hx : x.val % 2 = 1) :
    (dp (alternating_portInstance hP) x).val =
      evenIdx (nx (x.val / 4) (x.val / 2 % 2)).1 (nx (x.val / 4) (x.val / 2 % 2)).2 :=
  (dup_adj_odd x _ hx).mp (dp_adj _ x)

private theorem singular_adj (x y : Fin (2 * familyCount I)) :
    (singular I).Adj x y ↔ x.val / 2 = y.val / 2 ∧ x ≠ y := by
  simp only [singular, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, ne_eq, Fin.ext_iff]
  rw [show (I).2.1 = loopList n from rfl, mem_loopList, mem_loopList]
  have := x.isLt
  have := y.isLt
  have := familyCount_portInstance n nx
  constructor
  · rintro ⟨hne, h | h⟩ <;> exact ⟨by omega, hne⟩
  · rintro ⟨h, hne⟩
    refine ⟨hne, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one x.val with hx | hx
    · left; omega
    · right; omega

/-- **The circular instance of a port permutation is well formed with circular layout.** -/
theorem wellFormed_portInstance (hP : PortPerm n nx pv) : WellFormed .circular I := by
  have hD := alternating_portInstance hP
  have hfc := familyCount_portInstance n nx
  have hnd : (portList n nx).Nodup := nodup_pairList (p := 1)
    (fun _ _ => by unfold oddIdx; omega) (fun _ _ => by unfold evenIdx; omega)
    (fun _ _ _ _ _ _ h => by unfold oddIdx at h; omega)
  refine ⟨fun b hb => List.eq_of_mem_replicate hb, ⟨?_, ?_⟩, ⟨hnd, ?_⟩, ?_, hD.genome, ?_, ?_⟩
  · change (loopList n).Nodup
    exact List.Nodup.map (fun a b h => by simp only [Prod.mk.injEq] at h; omega) List.nodup_range
  · intro e he
    change e ∈ loopList n at he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    rw [List.mem_range] at hq
    constructor <;> simp only <;> omega
  · intro e he
    obtain ⟨q, hq, c, hc, rfl⟩ := mem_pairList.mp he
    have := hP.lt q c hq hc
    simp only [oddIdx, evenIdx]
    constructor <;> omega
  · intro u v w hv hw
    rw [singular_adj] at hv hw
    apply Fin.ext
    have := Fin.val_ne_of_ne hv.2
    have := Fin.val_ne_of_ne hw.2
    omega
  · intro u hu
    apply hu
    have := u.isLt
    refine ⟨⟨if u.val % 2 = 0 then u.val + 1 else u.val - 1, by split_ifs <;> omega⟩, ?_⟩
    rw [singular_adj]
    refine ⟨by split_ifs <;> simp only <;> omega, fun h => ?_⟩
    have := congrArg Fin.val h
    split_ifs at this <;> simp only at this <;> omega
  · intro u h
    exact h (hD.cover u)

end Instance

end Cslib.Bioinformatics.SigmaKDoubleDistance.Internal

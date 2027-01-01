/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EdgeColoring
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Enum
import Mathlib.Data.List.GetD

/-!
# NP-hardness of EDGE COLORING
-/

namespace MetaMathlibExt.Complexity.NPComplete.EdgeColoring

open BitstringEncoding Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open GraphColoring.Hardness GraphColoring.Transducer

private abbrev Edges := List (ℕ × ℕ)
private abbrev Bits := List Bool
private abbrev C := Fin 3

/-! ### Monotone tests on three distinct variables -/

-- The sign is the required value of at least one of the three variables.
private abbrev Test := Bool × ℕ × ℕ × ℕ

private def Valid (m : ℕ) (t : Test) : Prop :=
  t.2.1 < m ∧ t.2.2.1 < m ∧ t.2.2.2 < m ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧
    t.2.2.1 ≠ t.2.2.2

private def Pass (b : ℕ → Bool) (t : Test) : Prop :=
  b t.2.1 = t.1 ∨ b t.2.2.1 = t.1 ∨ b t.2.2.2 = t.1

private def tests (n : ℕ) (es : Edges) : List Test :=
  ((List.range (n + 1)).map fun u => (true, 3 * u, 3 * u + 1, 3 * u + 2)) ++
    es.flatMap fun e => (List.range 3).flatMap fun i => (List.range 3).map fun j =>
      (false, 3 * e.1 + i, 3 * e.2 + i, 3 * n + j)

private theorem tests_valid {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ t ∈ tests n es, Valid (3 * (n + 1)) t := by
  simp only [tests, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
  rintro _ (⟨u, hu, rfl⟩ | ⟨e, he, i, hi, j, hj, rfl⟩)
  · unfold Valid
    dsimp
    omega
  · obtain ⟨h₁, h₂, h₃⟩ := hb e he
    unfold Valid
    dsimp
    omega

private theorem tests_spec (n : ℕ) (es : Edges) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∃ b, ∀ t ∈ tests n es, Pass b t) ↔ ∃ c, ColProper c es := by
  simp only [tests, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
    List.mem_range, Pass]
  constructor
  · rintro ⟨b, hv, he⟩
    have pick (u : ℕ) : ∃ i : C, u ≤ n → b (3 * u + i.val) = true := by
      by_cases h : u ≤ n
      · rcases hv u (by omega) with h₀ | h₁ | h₂
        · exact ⟨0, fun _ => h₀⟩
        · exact ⟨1, fun _ => h₁⟩
        · exact ⟨2, fun _ => h₂⟩
      · exact ⟨0, fun h' => (h h').elim⟩
    choose c hc using pick
    refine ⟨c, fun e h eq => ?_⟩
    have h₁ := hc e.1 (hb e h).1.le
    rw [eq] at h₁
    simpa [h₁, hc e.2 (hb e h).2.le, hc n le_rfl] using
      he e h _ (c e.2).isLt _ (c n).isLt
  · rintro ⟨c, hc⟩
    refine ⟨fun k => decide ((c (k / 3)).val = k % 3), ?_, ?_⟩
    · intro u _
      simp only [decide_eq_true_eq, show 3 * u / 3 = u by omega,
        show (3 * u + 1) / 3 = u by omega, show (3 * u + 2) / 3 = u by omega]
      omega
    · intro e h i hi j _
      have hne := hc e h
      simp only [decide_eq_false_iff_not, show (3 * e.1 + i) / 3 = e.1 by omega,
        show (3 * e.2 + i) / 3 = e.2 by omega]
      omega

/-! ### Networks of seven-vertex components -/

-- Vertices 0–4 are ports; 5 and 6 have degree three inside the component.
private def p (g k : ℕ) := 7 * g + k

private def core (g : ℕ) : Edges :=
  [(p g 0, p g 5), (p g 2, p g 5), (p g 4, p g 5),
   (p g 1, p g 6), (p g 3, p g 6), (p g 4, p g 6), (p g 0, p g 3), (p g 1, p g 2)]

private def Rainbow (a b c : C) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

-- The arguments are the missing colors at ports 0–4, in order.
private def Gate (a b c d z : C) : Prop :=
  (a = b ∧ Rainbow c d z) ∨ (c = d ∧ Rainbow a b z)

private def network (N : ℕ) (ws : Edges) : EdgeColoringInstance :=
  (7 * N, (List.range N).flatMap core ++ ws, 3)

private def Routed (N : ℕ) (ws : Edges) : Prop :=
  (ws.flatMap fun e => [e.1, e.2]).Nodup ∧
    ∀ e ∈ ws, e.1 < 7 * N ∧ e.2 < 7 * N ∧ e.1 % 7 < 5 ∧ e.2 % 7 < 5 ∧
      (e.1 / 7 ≠ e.2 / 7 ∨ (e.1 % 7 = 0 ∧ e.2 % 7 = 2))

private def Solves (N : ℕ) (ws : Edges) (f : ℕ → C) : Prop :=
  (∀ g < N, Gate (f (p g 0)) (f (p g 1)) (f (p g 2)) (f (p g 3)) (f (p g 4))) ∧
    ∀ e ∈ ws, f e.1 = f e.2

private abbrev Ink := ℕ × ℕ → C

private def Touch (e d : ℕ × ℕ) : Prop :=
  e.1 = d.1 ∨ e.1 = d.2 ∨ e.2 = d.1 ∨ e.2 = d.2

private def Fits (f : Ink) (e d : ℕ × ℕ) : Prop := Touch e d → f e ≠ f d

private theorem fits_symm {f : Ink} {e d : ℕ × ℕ} (h : Fits f e d) : Fits f d e := by
  intro ht
  exact (h (by unfold Touch at *; grind)).symm

private theorem feasible_iff {es : Edges} (hn : es.Nodup) (n : ℕ) :
    EdgeColoringFeasible (n, es, 3) ↔ ∃ f, es.Pairwise (Fits f) := by
  unfold EdgeColoringFeasible
  dsimp only
  constructor
  · rintro ⟨cs, hl, hb, hc⟩
    let f : Ink := fun e => ⟨cs.getD (es.idxOf e) 0 % 3, Nat.mod_lt _ (by decide)⟩
    have hval (i : ℕ) (hi : i < es.length) : (f es[i]).val = cs.getD i 0 := by
      have h : i < cs.length := by omega
      simp only [f, hn.idxOf_getElem i hi, List.getD_eq_getElem _ _ h,
        Nat.mod_eq_of_lt (hb _ (List.getElem_mem h))]
    refine ⟨f, List.pairwise_iff_getElem.mpr ?_⟩
    intro i j hi hj hij ht he
    have h := hc i hi j hj hij.ne
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
    exact h ht ((hval i hi).symm.trans ((congrArg Fin.val he).trans (hval j hj)))
  · rintro ⟨f, hf⟩
    refine ⟨es.map (fun e => (f e).val), List.length_map _, ?_, ?_⟩
    · simp only [List.forall_mem_map]
      exact fun e _ => (f e).isLt
    · intro i hi j hj hij
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj,
        List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hj),
        List.getElem_map, List.getElem_map]
      intro ht he
      rw [List.pairwise_iff_getElem] at hf
      have h : Fits f es[i] es[j] := (lt_or_gt_of_ne hij).elim (hf i j hi hj)
        (fun h => fits_symm (hf j i hj hi h))
      exact h ht (Fin.ext he)

/-! ### Local colorings and their boundary values -/

private def third (a b : C) : C :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

private def Inner (a b c d t u x y : C) : Prop :=
  Rainbow a c t ∧ Rainbow b d u ∧ t ≠ u ∧ a ≠ x ∧ d ≠ x ∧ b ≠ y ∧ c ≠ y

private theorem boundary : ∀ a c t : C, Rainbow a c t → ∀ b d u : C, Rainbow b d u → t ≠ u →
    ∀ x : C, a ≠ x → d ≠ x → ∀ y : C, b ≠ y → c ≠ y →
      Gate (third a x) (third b y) (third c y) (third d x) (third t u) := by
  unfold Gate Rainbow
  decide +kernel

private theorem extendGate : ∀ a b c d z : C, Gate a b c d z → ∃ x y : C,
    let A := third a x
    let B := third b y
    let D := third d x
    let E := third c y
    let t := third A E
    let u := third B D
    Inner A B E D t u x y ∧ third A x = a ∧ third B y = b ∧ third E y = c ∧
      third D x = d ∧ third t u = z := by
  unfold Inner Gate Rainbow
  decide +kernel

private def proper (f : Ink) (g : ℕ) : Prop :=
  Inner (f (p g 0, p g 5)) (f (p g 1, p g 6)) (f (p g 2, p g 5)) (f (p g 3, p g 6))
    (f (p g 4, p g 5)) (f (p g 4, p g 6)) (f (p g 0, p g 3)) (f (p g 1, p g 2))

private def spare (f : Ink) (g : ℕ) : ℕ → C
  | 0 => third (f (p g 0, p g 5)) (f (p g 0, p g 3))
  | 1 => third (f (p g 1, p g 6)) (f (p g 1, p g 2))
  | 2 => third (f (p g 2, p g 5)) (f (p g 1, p g 2))
  | 3 => third (f (p g 3, p g 6)) (f (p g 0, p g 3))
  | _ => third (f (p g 4, p g 5)) (f (p g 4, p g 6))

private theorem proper_iff (f : Ink) (g : ℕ) : (core g).Pairwise (Fits f) ↔ proper f g := by
  simp [core, Fits, Touch, proper, Inner, Rainbow, p]
  tauto

private theorem spare_gate {f : Ink} {g : ℕ} (hp : proper f g) :
    Gate (spare f g 0) (spare f g 1) (spare f g 2) (spare f g 3) (spare f g 4) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hp
  exact boundary _ _ _ h₁ _ _ _ h₂ h₃ _ h₄ h₅ _ h₆ h₇

private theorem spare_iff {f : Ink} {g k : ℕ} (hp : proper f g) (hk : k < 5) (z : C) :
    (∀ e ∈ core g, e.1 = p g k ∨ e.2 = p g k → f e ≠ z) ↔ spare f g k = z := by
  have aux : ∀ a b c : C, a ≠ b → (a ≠ c ∧ b ≠ c ↔ third a b = c) := by decide
  obtain ⟨_, _, h₀, h₁, h₂, h₃, h₄⟩ := hp
  interval_cases k
  · simpa [core, p, spare] using aux _ _ z h₁
  · simpa [core, p, spare] using aux _ _ z h₃
  · simpa [core, p, spare] using aux _ _ z h₄
  · simpa [core, p, spare] using aux _ _ z h₂
  · simpa [core, p, spare] using aux _ _ z h₀

private def fill (a b c d x y : C) : Ink := fun e =>
  match e.1 % 7, e.2 % 7 with
  | 0, 5 => third a x
  | 1, 6 => third b y
  | 2, 5 => third c y
  | 3, 6 => third d x
  | 4, 5 => third (third a x) (third c y)
  | 4, 6 => third (third b y) (third d x)
  | 0, 3 => x
  | _, _ => y

private theorem fill_gate (g : ℕ) {a b c d z : C} (h : Gate a b c d z) :
    ∃ f : Ink, proper f g ∧ spare f g 0 = a ∧ spare f g 1 = b ∧ spare f g 2 = c ∧
      spare f g 3 = d ∧ spare f g 4 = z := by
  obtain ⟨x, y, hxy⟩ := extendGate _ _ _ _ _ h
  exact ⟨fill a b c d x y, by simpa [proper, spare, fill, p] using hxy⟩

/-! ### The network as an EDGE COLORING instance -/

private theorem core_bounds {e : ℕ × ℕ} {g : ℕ} (he : e ∈ core g) :
    e.1 / 7 = g ∧ e.2 / 7 = g ∧ e.1 < e.2 ∧ ¬(e.1 % 7 = 0 ∧ e.2 % 7 = 2) := by
  simp only [core, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [p] <;> omega

private theorem wire_pair {N : ℕ} {ws : Edges} (hr : Routed N ws) :
    (∀ e ∈ ws, e.1 ≠ e.2) ∧ ws.Pairwise (fun e d => ¬Touch e d) := by
  have h := hr.1
  simp only [List.Nodup, List.pairwise_flatMap, List.pairwise_cons, List.forall_mem_cons,
    List.Pairwise.nil, List.not_mem_nil, false_implies, implies_true, and_true] at h
  exact ⟨h.1, h.2.imp (fun he => by unfold Touch; tauto)⟩

private theorem outside {N : ℕ} {ws : Edges} (hr : Routed N ws) {e : ℕ × ℕ} {g : ℕ}
    (he : e ∈ core g) : e ∉ ws ∧ (e.2, e.1) ∉ ws := by
  have := core_bounds he
  constructor <;> intro h <;> have h' := hr.2 _ h <;> omega

private theorem network_good {N : ℕ} {ws : Edges} (hr : Routed N ws) :
    WellFormed (network N ws) := by
  obtain ⟨ne, dis⟩ := wire_pair hr
  have nw : ws.Nodup := dis.imp (fun {e d} h h' => h (.inl (congrArg Prod.fst h')))
  have rev (e) (he : e ∈ ws) : (e.2, e.1) ∉ ws := by
    intro h
    have : Std.Symm (fun e d => ¬Touch e d) := ⟨fun a b => by unfold Touch; grind⟩
    exact dis.set_pairwise he h (fun eq => ne e he (congrArg Prod.fst eq)) (Or.inr (.inl rfl))
  unfold WellFormed network
  dsimp only
  rw [List.nodup_append, List.nodup_flatMap]
  refine ⟨⟨⟨fun g _ => by simp [core, p], ?_⟩, nw, ?_⟩, ?_⟩
  · apply List.Pairwise.imp (R := (· < ·)) _ List.pairwise_lt_range
    intro g k h e hg hk
    have := core_bounds hg
    have := core_bounds hk
    omega
  · intro e he d hd h
    obtain ⟨g, _, h'⟩ := List.mem_flatMap.mp he
    exact (outside hr h').1 (h ▸ hd)
  · intro e he
    rw [List.mem_append] at he
    rcases he with he | he
    · obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp he
      have := core_bounds h
      have := List.mem_range.mp hg
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [List.mem_append, not_or]
      refine ⟨?_, (outside hr h).2⟩
      intro hh
      obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hh
      exact (core_bounds h).2.2.1.not_ge (core_bounds hk).2.2.1.le
    · refine ⟨(hr.2 e he).1, (hr.2 e he).2.1, ne e he, ?_⟩
      rw [List.mem_append, not_or]
      refine ⟨?_, rev e he⟩
      intro hh
      obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hh
      exact (outside hr hk).2 he

private def available (f : Ink) (v : ℕ) := spare f (v / 7) (v % 7)

private theorem available_iff {f : Ink} {N v : ℕ} (hf : ∀ g < N, proper f g)
    (hv : v < 7 * N) (hk : v % 7 < 5) (z : C) :
    (∀ e ∈ (List.range N).flatMap core, e.1 = v ∨ e.2 = v → f e ≠ z) ↔ available f v = z := by
  have hg : v / 7 < N := by omega
  unfold available
  rw [← spare_iff (hf _ hg) hk, show p (v / 7) (v % 7) = v from Nat.div_add_mod v 7]
  constructor
  · exact fun h e he => h e (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hg, he⟩)
  · intro h e he hv'
    obtain ⟨g, _, hge⟩ := List.mem_flatMap.mp he
    have := core_bounds hge
    have eq : v / 7 = g := by omega
    exact h e (eq.symm ▸ hge) hv'

private theorem network_proper {N : ℕ} {ws : Edges} (hr : Routed N ws) (f : Ink) :
    ((List.range N).flatMap core ++ ws).Pairwise (Fits f) ↔
      (∀ g < N, proper f g) ∧ ∀ e ∈ ws, available f e.1 = f e ∧ available f e.2 = f e := by
  rw [List.pairwise_append]
  have hc : ((List.range N).flatMap core).Pairwise (Fits f) ↔ ∀ g < N, proper f g := by
    simp only [List.pairwise_flatMap, proper_iff, List.mem_range]
    apply and_iff_left
    apply List.Pairwise.imp (R := (· < ·)) _ List.pairwise_lt_range
    intro i j hij e he d hd h
    have := core_bounds he
    have := core_bounds hd
    unfold Touch at h
    omega
  rw [hc]
  apply and_congr_right
  intro hf
  constructor
  · rintro ⟨_, h⟩ e he
    obtain ⟨h₁, h₂, k₁, k₂, -⟩ := hr.2 e he
    refine ⟨(available_iff hf h₁ k₁ _).mp ?_, (available_iff hf h₂ k₂ _).mp ?_⟩
    · exact fun d hd h' => h d hd e he (by unfold Touch; tauto)
    · exact fun d hd h' => h d hd e he (by unfold Touch; tauto)
  · intro hw
    refine ⟨(wire_pair hr).2.imp (fun h h' => (h h').elim), ?_⟩
    intro d hd e he h
    obtain ⟨h₁, h₂, k₁, k₂, -⟩ := hr.2 e he
    have h₃ := (available_iff hf h₁ k₁ _).mpr (hw e he).1 d hd
    have h₄ := (available_iff hf h₂ k₂ _).mpr (hw e he).2 d hd
    unfold Touch at h
    tauto

private theorem network_spec {N : ℕ} {ws : Edges} (hr : Routed N ws) :
    WellFormed (network N ws) ∧ EdgeColoringFeasible (network N ws) ↔ ∃ f, Solves N ws f := by
  have hg := network_good hr
  refine (and_iff_right hg).trans ((feasible_iff hg.1 (7 * N)).trans ?_)
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨hp, hw⟩ := (network_proper hr f).mp hf
    refine ⟨available f, fun g h => ?_, fun e he => (hw e he).1.trans (hw e he).2.symm⟩
    simpa [available, p, Nat.mul_add_div] using spare_gate (hp g h)
  · rintro ⟨s, hs, hw⟩
    have chooseInk (g : ℕ) : ∃ f : Ink, g < N → proper f g ∧
        ∀ k < 5, spare f g k = s (p g k) := by
      by_cases h : g < N
      · obtain ⟨f, h₀, h₁, h₂, h₃, h₄, h₅⟩ := fill_gate g (hs g h)
        refine ⟨f, fun _ => ⟨h₀, fun k hk => ?_⟩⟩
        interval_cases k <;> assumption
      · exact ⟨fun _ => 0, fun h' => (h h').elim⟩
    choose c hc using chooseInk
    let f : Ink := fun e => if e ∈ ws then s e.1 else c (e.1 / 7) e
    have he (g : ℕ) (e) (h : e ∈ core g) : f e = c g e := by
      simp only [f, (outside hr h).1, ↓reduceIte, (core_bounds h).1]
    have agree (g : ℕ) (hg : g < N) : proper f g ∧ ∀ k < 5, spare f g k = s (p g k) := by
      have h := hc g hg
      unfold proper at h ⊢
      have h' := he g
      simp only [core, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true] at h'
      obtain ⟨ha, hb, ht, hc, hd, hu, hx, hy⟩ := h'
      refine ⟨by simpa only [ha, hb, ht, hc, hd, hu, hx, hy] using h.1, ?_⟩
      intro k hk
      have hh := h.2 k hk
      interval_cases k <;> simpa only [spare, ha, hb, ht, hc, hd, hu, hx, hy] using hh
    have av (v : ℕ) (hv : v < 7 * N) (hk : v % 7 < 5) : available f v = s v := by
      exact ((agree (v / 7) (by omega)).2 _ hk).trans (congrArg s (Nat.div_add_mod v 7))
    refine ⟨f, (network_proper hr f).mpr ⟨fun g h => (agree g h).1, ?_⟩⟩
    intro e h
    obtain ⟨h₁, h₂, k₁, k₂, -⟩ := hr.2 e h
    rw [av _ h₁ k₁, av _ h₂ k₂, show f e = s e.1 by simp [f, h], hw e h]
    exact ⟨rfl, rfl⟩

/-! ### Wiring a test list -/

-- Each test occupies six rows of `m` components and one extra component beyond the grid.
private def bus (m g : ℕ) : Edges :=
  [(p g 2, p (g + m) 0), (p g 3, p (g + m) 1)]

private def stop (m r : ℕ) := 6 * r * m
private def base (m r : ℕ) := stop m r + m
private def tap (m i : ℕ) (s : Bool) (v : ℕ) := stop m i + (if s then m else 2 * m) + v

private def check (m r i : ℕ) (t : Test) : Edges :=
  let g := base m r + i
  let x := tap m i t.1 t.2.1
  let y := tap m i t.1 t.2.2.1
  let z := tap m i t.1 t.2.2.2
  [(p g 0, p g 2), (p g 1, p x 4), (p (x + m) 4, p y 4),
   (p (y + m) 4, p z 4), (p (z + m) 4, p g 3)]

private def wires (m : ℕ) (ts : List Test) : Edges :=
  ((List.range (stop m ts.length)).flatMap (bus m)) ++
    ts.zipIdx.flatMap fun q => check m ts.length q.2 q.1

private def size (m : ℕ) (ts : List Test) := base m ts.length + ts.length

private def ends (es : Edges) := es.flatMap fun e => [e.1, e.2]

private theorem stop_succ (m i : ℕ) : stop m (i + 1) = stop m i + 6 * m := by
  simp [stop, Nat.mul_add, Nat.add_mul]

private theorem stop_mono (m : ℕ) {i j : ℕ} (h : i ≤ j) : stop m i ≤ stop m j :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

private theorem tap_bounds {v m : ℕ} (hv : v < m) (s : Bool) (i : ℕ) :
    stop m i ≤ tap m i s v ∧ tap m i s v + m < stop m (i + 1) := by
  rw [stop_succ]
  unfold tap
  split <;> omega

private theorem check_nodup {t : Test} {m r i : ℕ} (ht : Valid m t) :
    (ends (check m r i t)).Nodup := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ht
  simp [ends, check, tap, p]
  omega

private theorem check_ends {t : Test} {m r i a : ℕ} (ht : Valid m t)
    (ha : a ∈ ends (check m r i t)) :
    (a / 7 = base m r + i ∧ a % 7 < 4) ∨
      (stop m i ≤ a / 7 ∧ a / 7 < stop m (i + 1) ∧ a % 7 = 4) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := ht
  have := tap_bounds h₁ t.1 i
  have := tap_bounds h₂ t.1 i
  have := tap_bounds h₃ t.1 i
  simp only [ends, check, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false, p] at ha
  omega

private theorem bus_ends {m g a : ℕ} (ha : a ∈ ends (bus m g)) :
    a / 7 ≤ g + m ∧ a % 7 < 4 := by
  simp [ends, bus, p] at ha
  omega

private theorem wires_nodup {m : ℕ} {ts : List Test} (hv : ∀ t ∈ ts, Valid m t) :
    (ends (wires m ts)).Nodup := by
  unfold ends wires
  rw [List.flatMap_append, List.flatMap_assoc, List.flatMap_assoc, List.nodup_append]
  refine ⟨List.nodup_flatMap.mpr ⟨?_, ?_⟩, List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_⟩
  · intro g _
    simp [bus, p]
    omega
  · apply List.Pairwise.imp (R := (· < ·)) _ List.pairwise_lt_range
    intro i j hij a ha hb
    simp [bus, p] at ha hb
    omega
  · rw [List.forall_mem_zipIdx]
    exact fun i hi => check_nodup (hv _ (List.getElem_mem hi))
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij a ha hb
    simp only [List.getElem_zipIdx, Nat.zero_add] at ha hb
    simp only [List.length_zipIdx] at hi hj
    have := check_ends (hv _ (List.getElem_mem hi)) ha
    have := check_ends (hv _ (List.getElem_mem hj)) hb
    have : stop m (i + 1) ≤ stop m j := stop_mono m hij
    omega
  · intro a ha b hb h
    obtain ⟨g, hg, hag⟩ := List.mem_flatMap.mp ha
    obtain ⟨⟨t, i⟩, hi, hbi⟩ := List.mem_flatMap.mp hb
    simp only [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hi
    obtain ⟨hi, rfl⟩ := hi
    have := check_ends (hv _ (List.getElem_mem hi)) hbi
    have := bus_ends hag
    have := List.mem_range.mp hg
    unfold base at *
    omega

private theorem routed {m : ℕ} {ts : List Test} (hm : 0 < m) (hv : ∀ t ∈ ts, Valid m t) :
    Routed (size m ts) (wires m ts) := by
  refine ⟨wires_nodup hv, ?_⟩
  simp only [wires, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_zipIdx,
    List.mem_range, Nat.zero_add]
  constructor
  · intro g hg
    simp only [bus, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, p, size, base]
    omega
  · intro i hi
    obtain ⟨h₁, h₂, h₃, -⟩ := hv _ (List.getElem_mem hi)
    have := tap_bounds h₁ ts[i].1 i
    have := tap_bounds h₂ ts[i].1 i
    have := tap_bounds h₃ ts[i].1 i
    have : stop m (i + 1) ≤ stop m ts.length := stop_mono m hi
    simp only [check, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, p, size, base]
    unfold tap at *
    omega

/-! ### Reading the Boolean assignment -/

private def bit (f : ℕ → C) (g : ℕ) : Bool := decide (f (p g 0) = f (p g 1))

private theorem uniqueThird : ∀ a b x y : C, Rainbow a b x → Rainbow a b y → x = y := by
  unfold Rainbow
  decide

private theorem readBit {m : ℕ} {ts : List Test} {f : ℕ → C}
    (hf : Solves (size m ts) (wires m ts) f) {g : ℕ} (hg : g < stop m ts.length) :
    bit f (g + m) = !(bit f g) ∧
      (bit f g = true → f (p g 4) = f (p (g + m) 4)) := by
  have h := hf.2
  simp only [wires, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range,
    bus, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨h₀, h₁⟩ := h.1 g hg
  have hgate := hf.1 g (by unfold size base; omega)
  have hnext := hf.1 (g + m) (by unfold size base; omega)
  unfold Gate at hgate
  rw [h₀, h₁] at hgate
  unfold bit
  rcases hgate with ⟨eq, h⟩ | ⟨eq, h⟩
  · refine ⟨by simp [eq, h.1], fun _ => ?_⟩
    exact uniqueThird _ _ _ _ h (hnext.resolve_left fun h' => h.1 h'.1).2
  · simp [eq, h.1]

private theorem readTap {m : ℕ} {ts : List Test} {f : ℕ → C}
    (hf : Solves (size m ts) (wires m ts) f) {v i : ℕ} (hv : v < m) (hi : i < ts.length)
    (s : Bool) (h : bit f v ≠ s) :
    f (p (tap m i s v) 4) = f (p (tap m i s v + m) 4) := by
  have hb (j : ℕ) (hj : j ≤ 6 * ts.length) :
      bit f (j * m + v) = if j % 2 = 0 then bit f v else !bit f v := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hl := Nat.mul_le_mul_right m hj
      rw [Nat.succ_mul] at hl
      rw [Nat.succ_mul, Nat.add_right_comm, (readBit hf (g := j * m + v)
        (by unfold stop; omega)).1, ih (by omega)]
      split_ifs <;> first | omega | simp
  have hstop : stop m (i + 1) ≤ stop m ts.length := stop_mono m hi
  have := tap_bounds hv s i
  apply (readBit hf (g := tap m i s v) (by omega)).2
  cases s
  · have he := hb (6 * i + 2) (by omega)
    rw [ite_eq_left (by omega), Nat.add_mul] at he
    simpa [tap, stop, he] using (Bool.eq_true_of_not_eq_false h)
  · have he := hb (6 * i + 1) (by omega)
    rw [ite_eq_right (by omega), Nat.add_mul, one_mul] at he
    simp [tap, stop, he, h]

private theorem sound {m : ℕ} {ts : List Test} (hv : ∀ t ∈ ts, Valid m t) {f : ℕ → C}
    (hf : Solves (size m ts) (wires m ts) f) : ∀ t ∈ ts, Pass (bit f) t := by
  intro t ht
  obtain ⟨h₁, h₂, h₃, -⟩ := hv _ ht
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
  unfold Pass
  by_contra! hn
  have h := hf.2
  simp only [wires, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_zipIdx',
    check, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨ha, hb, hc, hd, he⟩ := h.2 i hi
  have eq := hb.trans ((readTap hf h₁ hi _ hn.1).trans (hc.trans
    ((readTap hf h₂ hi _ hn.2.1).trans (hd.trans ((readTap hf h₃ hi _ hn.2.2).trans he)))))
  have hg := hf.1 (base m ts.length + i) (by unfold size; omega)
  unfold Gate Rainbow at hg
  grind

/-! ### Port colors for a satisfying assignment -/

private def phase (m : ℕ) (b : ℕ → Bool) (g : ℕ) :=
  if g / m % 2 = 0 then b (g % m) else !b (g % m)

private def fromColor (b : ℕ → Bool) (t : Test) (v : ℕ) : C :=
  if v = t.2.1 then 0 else if b t.2.1 = t.1 then 1 else
    if v = t.2.2.1 then 0 else if b t.2.2.1 = t.1 then 1 else 0

private def toColor (b : ℕ → Bool) (t : Test) (v : ℕ) : C :=
  if b v = t.1 then 1 else fromColor b t v

private def pigment (m : ℕ) (ts : List Test) (b : ℕ → Bool) (g : ℕ) : C :=
  let t := ts.getD (g / m / 6) (false, 0, 0, 0)
  if g / m % 6 ≤ (if t.1 then 2 else 3) then fromColor b t (g % m) else toColor b t (g % m)

private def channels (s : Bool) (z : C) : C × C :=
  if s then (0, 0) else (z + 1, z + 2)

private def paint (m : ℕ) (ts : List Test) (b : ℕ → Bool) (g k : ℕ) : C :=
  let z := pigment m ts b
  let s := phase m b
  let l := channels (s g) (z g)
  let r := channels (s (g + m)) (z (g + m))
  if g < base m ts.length then
    match k with
    | 0 => l.1
    | 1 => l.2
    | 2 => r.1
    | 3 => r.2
    | _ => if s g then z (g + m) else z g
  else if k = 3 then 1 else if k = 4 then 2 else 0

private theorem channel_gate : ∀ (s : Bool) (u v : C),
    Gate (channels s u).1 (channels s u).2 (channels (!s) v).1 (channels (!s) v).2
      (if s then v else u) := by
  unfold Gate Rainbow
  decide

private theorem paint_gate {m : ℕ} (hm : 0 < m) (ts : List Test) (b : ℕ → Bool) (g : ℕ) :
    Gate (paint m ts b g 0) (paint m ts b g 1) (paint m ts b g 2)
      (paint m ts b g 3) (paint m ts b g 4) := by
  have hs : phase m b (g + m) = !(phase m b g) := by
    simp only [phase, Nat.add_div_right _ hm, Nat.add_mod_right]
    split_ifs <;> first | omega | simp
  by_cases h : g < base m ts.length
  · simp only [paint, h, ↓reduceIte, hs]
    exact channel_gate _ _ _
  · simp [paint, h, Gate, Rainbow]

private theorem paint_tap {m i v : ℕ} {ts : List Test} (hv : v < m) (hi : i < ts.length)
    (b : ℕ → Bool) :
    paint m ts b (tap m i ts[i].1 v) 4 = fromColor b ts[i] v ∧
      paint m ts b (tap m i ts[i].1 v + m) 4 = toColor b ts[i] v := by
  have hm : 0 < m := by omega
  have hf := tap_bounds hv ts[i].1 i
  have hstop : stop m (i + 1) ≤ stop m ts.length := stop_mono m hi
  have h₁ : tap m i ts[i].1 v < base m ts.length := by unfold base; omega
  have h₂ : tap m i ts[i].1 v + m < base m ts.length := by unfold base; omega
  have div : tap m i ts[i].1 v / m = 6 * i + (if ts[i].1 then 1 else 2) := by
    rw [show tap m i ts[i].1 v = m * (6 * i + (if ts[i].1 then 1 else 2)) + v by
      unfold tap stop
      split <;> ring, Nat.mul_add_div hm, Nat.div_eq_of_lt hv, Nat.add_zero]
  have rem : tap m i ts[i].1 v % m = v := by
    unfold tap stop
    split <;> simp [Nat.add_assoc, Nat.mod_eq_of_lt hv, Nat.add_mod]
  simp only [paint, h₁, h₂, ↓reduceIte, phase, pigment, Nat.add_div_right _ hm,
    Nat.add_mod_right, div, rem]
  cases hs : ts[i].1 <;> cases hb : b v <;>
    simp only [hs, hb, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, Nat.reduceAdd,
      show (6 * i + 1) / 6 = i by omega, show (6 * i + 2) / 6 = i by omega,
      show (6 * i + 3) / 6 = i by omega, show (6 * i + 4) / 6 = i by omega,
      List.getD_eq_getElem _ _ hi, toColor] <;> split_ifs <;> first | omega | simp_all

private theorem paint_check {m i : ℕ} {ts : List Test} (hi : i < ts.length) (b : ℕ → Bool)
    (hv : Valid m ts[i]) (h : Pass b ts[i]) :
    ∀ e ∈ check m ts.length i ts[i],
      paint m ts b (e.1 / 7) (e.1 % 7) = paint m ts b (e.2 / 7) (e.2 % 7) := by
  obtain ⟨ha, hb, hc, hx, hy, hz⟩ := hv
  have h₁ := paint_tap ha hi b
  have h₂ := paint_tap hb hi b
  have h₃ := paint_tap hc hi b
  have anchor (k : ℕ) : paint m ts b (base m ts.length + i) k =
      if k = 3 then 1 else if k = 4 then 2 else 0 := by simp [paint]
  unfold Pass at h
  simp [check, p, Nat.mul_add_div, anchor, h₁, h₂, h₃, toColor, fromColor]
  grind

private theorem gates_spec {m : ℕ} {ts : List Test} (hm : 0 < m) (hv : ∀ t ∈ ts, Valid m t) :
    (∃ f, Solves (size m ts) (wires m ts) f) ↔ ∃ b, ∀ t ∈ ts, Pass b t := by
  refine ⟨fun ⟨_, hf⟩ => ⟨_, sound hv hf⟩, ?_⟩
  rintro ⟨b, hb⟩
  refine ⟨fun x => paint m ts b (x / 7) (x % 7), ?_, ?_⟩
  · intro g _
    simpa [p, Nat.mul_add_div] using paint_gate hm ts b g
  · simp only [wires, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range,
      List.forall_mem_zipIdx']
    refine ⟨?_, fun i hi =>
      paint_check hi b (hv _ (List.getElem_mem hi)) (hb _ (List.getElem_mem hi))⟩
    intro g hg
    have h₁ : g < base m ts.length := by unfold base; omega
    have h₂ : g + m < base m ts.length := by unfold base; omega
    simp [bus, p, Nat.mul_add_div, paint, h₁, h₂]

/-! ### Polynomial time on encoded graphs -/

-- The first field is the unary 3-COLOR input, the second the corresponding simple graph.
private abbrev Input := Bits × GraphColoring.GraphColoringInstance

private def convert (a : Input) : EdgeColoringInstance :=
  let n := 4 * a.1.length
  let m := 3 * (n + 1)
  let ts := tests n a.2.2.1
  network (size m ts) (wires m ts)

open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul const cons nil listMap listFlatMap)

private theorem polyTests : PolyRaw (fun a : Input => tests (4 * a.1.length) a.2.2.1) := by
  have hn : PolyRaw (fun a : Input => 4 * a.1.length) := natMul (const 4) (fst.comp PolyRaw.length)
  have hr := (natAdd hn (const 1)).range (4 * Polynomial.X + 1) fun a => by
    have h := PolyRaw.length_le_encode_list a.1
    rw [PolyRaw.encode_prod]
    simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    omega
  unfold tests
  refine PolyRaw.append (listMap (f := fun _ u => (true, 3 * u, 3 * u + 1, 3 * u + 2)) hr ?_) ?_
  · have h : PolyRaw (fun q : Input × ℕ => 3 * q.2) := natMul (const 3) snd
    exact pair (const true) (pair h (pair (natAdd h (const 1)) (natAdd h (const 2))))
  · refine listFlatMap (f := fun (a : Input) (e : ℕ × ℕ) => (List.range 3).flatMap fun i =>
      (List.range 3).map fun j => (false, 3 * e.1 + i, 3 * e.2 + i, 3 * (4 * a.1.length) + j))
      (snd.comp snd_fst) ?_
    refine listFlatMap (f := fun (q : Input × ℕ × ℕ) i => (List.range 3).map fun j =>
      (false, 3 * q.2.1 + i, 3 * q.2.2 + i, 3 * (4 * q.1.1.length) + j)) (const (List.range 3)) ?_
    refine listMap (f := fun (q : (Input × ℕ × ℕ) × ℕ) j =>
      (false, 3 * q.1.2.1 + q.2, 3 * q.1.2.2 + q.2, 3 * (4 * q.1.1.1.length) + j))
      (const (List.range 3)) ?_
    exact pair (const false) (pair
      (natAdd (natMul (const 3) (fst.comp (fst.comp snd_fst))) (fst.comp snd))
      (pair (natAdd (natMul (const 3) (fst.comp (fst.comp snd_snd))) (fst.comp snd))
        (natAdd (natMul (const 3) (fst.comp (fst.comp (fst.comp hn)))) snd)))

private theorem polyP {α : Type} [BitstringEncoding α] {g : α → ℕ} (h : PolyRaw g) (k : ℕ) :
    PolyRaw (fun a => p (g a) k) := natAdd (natMul (const 7) h) (const k)

private theorem polyCore : PolyRaw core := by
  have h := polyP (PolyRaw.id (α := ℕ))
  exact cons (pair (h 0) (h 5)) (cons (pair (h 2) (h 5)) (cons (pair (h 4) (h 5))
    (cons (pair (h 1) (h 6)) (cons (pair (h 3) (h 6)) (cons (pair (h 4) (h 6))
      (cons (pair (h 0) (h 3)) (cons (pair (h 1) (h 2)) nil)))))))

private abbrev Circuit := Bits × List Test

private def width (q : Circuit) := 3 * (4 * q.1.length + 1)

private theorem polyWidth : PolyRaw width :=
  natMul (const 3) (natAdd (natMul (const 4) (fst.comp PolyRaw.length)) (const 1))

private theorem polyStop : PolyRaw (fun q : Circuit => stop (width q) q.2.length) :=
  natMul (natMul (const 6) (snd.comp PolyRaw.length)) polyWidth

private theorem polyCheck : PolyRaw (fun q : Circuit × Test × ℕ =>
    check (width q.1) q.1.2.length q.2.2 q.2.1) := by
  have hm : PolyRaw (fun q : Circuit × Test × ℕ => width q.1) := fst.comp polyWidth
  have hi : PolyRaw (fun q : Circuit × Test × ℕ => q.2.2) := snd_snd
  have hg := natAdd (natAdd (fst.comp polyStop) hm) hi
  have hs := natAdd (natMul (natMul (const 6) hi) hm)
    (PolyRaw.ite (snd_fst.comp fst) hm (natMul (const 2) hm))
  have hx := natAdd hs (snd_fst.comp snd_fst)
  have hy := natAdd hs (snd_fst.comp (snd.comp snd_fst))
  have hz := natAdd hs (snd_fst.comp (snd.comp snd_snd))
  exact cons (pair (polyP hg 0) (polyP hg 2)) (cons (pair (polyP hg 1) (polyP hx 4))
    (cons (pair (polyP (natAdd hx hm) 4) (polyP hy 4))
      (cons (pair (polyP (natAdd hy hm) 4) (polyP hz 4))
        (cons (pair (polyP (natAdd hz hm) 4) (polyP hg 3)) nil))))

private theorem polyConvert : PolyRaw convert := by
  have hn : PolyRaw (fun q : Circuit => size (width q) q.2) :=
    natAdd (natAdd polyStop polyWidth) (snd.comp PolyRaw.length)
  let B : Polynomial ℕ := (6 * Polynomial.X + 1) * (3 * (4 * Polynomial.X + 1)) + Polynomial.X
  have hb (q : Circuit) : size (width q) q.2 ≤ B.eval (bitEncode q).length := by
    have h₁ := PolyRaw.length_le_encode_list q.1
    have h₂ := PolyRaw.length_le_encode_list q.2
    rw [PolyRaw.encode_prod]
    simp only [B, size, base, stop, width, List.length_append, length_delimit,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    rw [← Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hs := polyStop.range B fun q => le_trans (by unfold size base; omega) (hb q)
  have hc := listFlatMap (f := fun _ => core) (hn.range B hb) (snd.comp polyCore)
  have hbus := listFlatMap (f := fun q => bus (width q)) hs (by
    have h : PolyRaw (fun q : Circuit × ℕ => q.2) := snd
    have h' := natAdd h (fst.comp polyWidth)
    exact cons (pair (polyP h 2) (polyP h' 0)) (cons (pair (polyP h 3) (polyP h' 1)) nil))
  have ht := PolyRaw.listFlatMapIdx (f := fun q : Circuit => fun b : Test × ℕ =>
    check (width q) q.2.length b.2 b.1) snd polyCheck
  exact (pair fst polyTests).comp (pair (natMul (const 7) hn)
    (pair (hc.append (hbus.append ht)) (const 3)))

private theorem correct (n : ℕ) (es : Edges) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    edgeColoringDec (bitEncode (convert (encodeE n es, target n es))) = col3Dec (encodeE n es) := by
  have hlen : es.length ≤ (edgeBits es).length := by
    clear hb
    induction es with
    | nil => simp
    | cons e l ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at *
      omega
  let k := 4 * (encodeE n es).length
  have hk : n + 3 * es.length ≤ k := by
    simp only [k, encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hw := wellFormed_target (n := n) (es := es) fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg (e) (he : e ∈ gad n es) : e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧
      e.1 ≠ e.2 := ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  have hv := tests_valid (n := k) (es := gad n es) fun e he =>
    ⟨(hg e he).1.trans_le hk, (hg e he).2.1.trans_le hk, (hg e he).2.2⟩
  have hm : 0 < 3 * (k + 1) := by omega
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right
    (show ∀ e ∈ es, e.1 < n ∧ e.2 < n from fun e h => ⟨(hb e h).1, (hb e h).2.1⟩),
    ← colorable_target_iff hb]
  simp only [edgeColoringDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact (network_spec (routed hm hv)).trans ((gates_spec hm hv).trans
    ((tests_spec k (gad n es) (fun e he =>
      ⟨(hg e he).1.trans_le hk, (hg e he).2.1.trans_le hk⟩)).trans
        (colorable_iff_exists_colProper hg).symm))

/-- **SAT reduces to EDGE COLORING.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), EDGE COLORING; I. Holyer, "The NP-completeness of edge-coloring" (1981).
-/
public theorem satDec_polyManyOneRed_edgeColoring :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec edgeColoringDec := by
  obtain ⟨F, hF, henc⟩ := polyConvert
  have h := FrameLoop.polyPack
    (isPolyTime_reduceCol.comp Complexity.KeyTheorems.PHCollapse.polyEncode)
    (isPolyTime_reduceCol.comp isPolyTime_convF)
  refine ⟨_, h.comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  simp only [Function.comp_apply, satDec_eq_col3Dec_reduceCol, hx, convF_encodeE,
    ← PolyRaw.encode_pair, henc]
  exact (correct n es hb).symm

end MetaMathlibExt.Complexity.NPComplete.EdgeColoring

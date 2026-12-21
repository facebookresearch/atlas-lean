/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MatchingCutDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.HamPathCheck
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to MATCHING CUT

We use the SAT-to-3-COLOR map `Cslib.Complexity.Karp.reduceCol`, including its handling of
undecodable strings. The construction below reduces its outputs to MATCHING CUT.

A constraint `(a, b, z)` asks that `z` be on the side of `a` or of `b`. Each of three triangles
forces its two fresh vertices onto the same side of the cut as one original vertex. Joining one
copy of `z` to a copy of each input then realizes the constraint without spending any crossing
edge at an original vertex. Even repeated constraints get disjoint sets of fresh vertices.

Two anchors name the sides. Three signals `x, y, z` at each source vertex select colors by
`x` being on the first side, `y` on the second, or `z` on the second, respectively. The constraint
`(y, z, x)` ensures at least one selection. Each source edge forbids a common selection at its
ends. Requiring each signal to take an anchor's side rules out a nontrivial cut with equal anchors.

With `n` vertices and `m` listed edges, the two anchors and `3n` signals are followed by six
fresh vertices for each of `4n + 3m` constraints. To write all `2 + 27n + 18m` labels in binary,
we reuse `GraphColoring.Transducer.convF` for its consecutive numbering of fresh vertices. The
proof of `stream_instance` combines the resulting streams by polynomial-time scans and bounded
iteration; `cut_correct` proves the equivalence independently of that implementation.

Source: the construction from the outputs of `reduceCol` to MATCHING CUT is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MatchingCut

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

private abbrev Edges := List (ℕ × ℕ)
private abbrev Tests := List (ℕ × ℕ × ℕ)

private def Fits (n : ℕ) (ts : Tests) : Prop :=
  ∀ t ∈ ts, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n

private def Holds (f : ℕ → Bool) (ts : Tests) : Prop :=
  ∀ t ∈ ts, f t.2.2 = f t.1 ∨ f t.2.2 = f t.2.1

private def triangle (a j : ℕ) : Edges := [(a, j), (a, j + 1), (j, j + 1)]

private def wires (j a b z : ℕ) : Edges :=
  triangle a j ++ triangle b (j + 2) ++ triangle z (j + 4) ++ [(j, j + 4), (j + 2, j + 4)]

private def network : ℕ → Tests → Edges
  | _, [] => []
  | j, (a, b, z) :: ts => wires j a b z ++ network (j + 6) ts

private theorem wire_bounds {j a b z : ℕ} (ha : a < j) (hb : b < j) (hz : z < j) :
    (wires j a b z).Nodup ∧ ∀ e ∈ wires j a b z, e.1 < e.2 ∧ j ≤ e.2 ∧ e.2 < j + 6 := by
  constructor
  · simp only [wires, triangle, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    omega
  · rintro ⟨x, y⟩ h
    simp only [wires, triangle, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h
    dsimp only
    omega

private theorem net_bounds {ts : Tests} {j : ℕ} (h : Fits j ts) :
    (network j ts).Nodup ∧ ∀ e ∈ network j ts, e.1 < e.2 ∧ j ≤ e.2 ∧ e.2 < j + 6 * ts.length := by
  induction ts generalizing j with
  | nil => simp [network]
  | cons t ts ih =>
    obtain ⟨a, b, z⟩ := t
    obtain ⟨ha, hb, hz⟩ := h (a, b, z) (by simp)
    obtain ⟨hn, he⟩ := wire_bounds ha hb hz
    obtain ⟨hn', he'⟩ := ih (j := j + 6) (by
      intro t ht
      obtain ⟨h₁, h₂, h₃⟩ := h t (List.mem_cons_of_mem _ ht)
      omega)
    rw [network, List.nodup_append]
    refine ⟨⟨hn, hn', ?_⟩, ?_⟩
    · rintro e h₁ _ h₂ rfl
      exact (he e h₁).2.2.not_ge (he' e h₂).2.1
    · intro e hm
      rw [List.length_cons]
      rcases List.mem_append.mp hm with h₁ | h₂
      · have := he e h₁
        omega
      · have := he' e h₂
        omega

private def Cross (f : ℕ → Bool) (es : Edges) (x y : ℕ) : Prop :=
  ((x, y) ∈ es ∨ (y, x) ∈ es) ∧ f y ≠ f x

private def Safe (f : ℕ → Bool) (es : Edges) : Prop :=
  ∀ ⦃x y w⦄, Cross f es x y → Cross f es x w → y = w

private theorem cross_append {f : ℕ → Bool} {es ds : Edges} {x y : ℕ} :
    Cross f (es ++ ds) x y ↔ Cross f es x y ∨ Cross f ds x y := by
  simp only [Cross, List.mem_append]
  tauto

-- All possible crossings of one constraint have the same center. At least one arm is absent.
private theorem wires_safe {f : ℕ → Bool} {j a b z : ℕ}
    (ha : f j = f a ∧ f (j + 1) = f a) (hb : f (j + 2) = f b ∧ f (j + 3) = f b)
    (hz : f (j + 4) = f z ∧ f (j + 5) = f z) (ht : f z = f a ∨ f z = f b) :
    Safe f (wires j a b z) ∧ ∀ x y, Cross f (wires j a b z) x y → j ≤ x ∧ x < j + 6 := by
  have arm (x y : ℕ) (h : (x, y) ∈ wires j a b z) (hne : f y ≠ f x) :
      (x = j ∧ y = j + 4 ∧ f z ≠ f a) ∨ (x = j + 2 ∧ y = j + 4 ∧ f z ≠ f b) := by
    simp only [wires, triangle, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h
    rcases h with (((h | h | h) | (h | h | h)) | (h | h | h)) | (h | h) <;>
      obtain ⟨rfl, rfl⟩ := h <;>
      simp only [ha.1, ha.2, hb.1, hb.2, hz.1, hz.2, ne_eq, not_true_eq_false] at hne
    · exact .inl ⟨rfl, rfl, hne⟩
    · exact .inr ⟨rfl, rfl, hne⟩
  have both (x y) (h : Cross f (wires j a b z) x y) :
      ((x = j ∧ y = j + 4 ∨ y = j ∧ x = j + 4) ∧ f z ≠ f a) ∨
      ((x = j + 2 ∧ y = j + 4 ∨ y = j + 2 ∧ x = j + 4) ∧ f z ≠ f b) := by
    rcases h with ⟨h | h, ne⟩
    · rcases arm x y h ne with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
      · exact .inl ⟨.inl ⟨h₁, h₂⟩, h₃⟩
      · exact .inr ⟨.inl ⟨h₁, h₂⟩, h₃⟩
    · rcases arm y x h ne.symm with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
      · exact .inl ⟨.inr ⟨h₁, h₂⟩, h₃⟩
      · exact .inr ⟨.inr ⟨h₁, h₂⟩, h₃⟩
  constructor
  · intro x y w hy hw
    rcases both x y hy with ⟨h, h₁⟩ | ⟨h, h₁⟩ <;>
      rcases both x w hw with ⟨k, h₂⟩ | ⟨k, h₂⟩
    · omega
    · exact (ht.elim h₁ h₂).elim
    · exact (ht.elim h₂ h₁).elim
    · omega
  · intro x y h
    rcases both x y h with h | h <;> omega

private theorem extend_cut {j : ℕ} {ts : Tests} (h : Fits j ts) (f : ℕ → Bool) (hf : Holds f ts) :
    ∃ g : ℕ → Bool, (∀ x < j, g x = f x) ∧ Safe g (network j ts) ∧
      ∀ x y, Cross g (network j ts) x y → j ≤ x := by
  induction ts generalizing j f with
  | nil => exact ⟨f, fun _ _ => rfl, by simp [Safe, Cross, network], by simp [Cross, network]⟩
  | cons t ts ih =>
    obtain ⟨a, b, z⟩ := t
    obtain ⟨ha, hb, hz⟩ := h (a, b, z) (by simp)
    dsimp only at ha hb hz
    let p (x : ℕ) := if x < j then f x else if x < j + 2 then f a else
      if x < j + 4 then f b else f z
    have hp (x) (hx : x < j) : p x = f x := ite_eq_left hx
    have ht (t) (ht : t ∈ ts) := h t (List.mem_cons_of_mem _ ht)
    obtain ⟨g, hg, hs, hl⟩ := ih (j := j + 6) (by intro t h₁; have := ht t h₁; omega) p (by
      intro t h₁
      obtain ⟨hx, hy, hw⟩ := ht t h₁
      rw [hp _ hx, hp _ hy, hp _ hw]
      exact hf _ (List.mem_cons_of_mem _ h₁))
    have old (x) (hx : x < j) : g x = f x := (hg x (by omega)).trans (hp x hx)
    have test : g z = g a ∨ g z = g b := by
      rw [old z hz, old a ha, old b hb]
      exact hf (a, b, z) (by simp)
    obtain ⟨hs', hl'⟩ := wires_safe (j := j) (a := a) (b := b) (z := z) (f := g)
      (by rw [old a ha, hg j (by omega), hg (j + 1) (by omega)]; simp [p])
      (by rw [old b hb, hg (j + 2) (by omega), hg (j + 3) (by omega)]; simp [p])
      (by rw [old z hz, hg (j + 4) (by omega), hg (j + 5) (by omega)]; simp [p]) test
    rw [network]
    refine ⟨g, old, ?_, ?_⟩
    · intro x y w hy hw
      rcases cross_append.mp hy with hy | hy <;> rcases cross_append.mp hw with hw | hw
      · exact hs' hy hw
      · exact ((hl' x y hy).2.not_ge (hl x w hw)).elim
      · exact ((hl' x w hw).2.not_ge (hl x y hy)).elim
      · exact hs hy hw
    · intro x y hy
      exact (cross_append.mp hy).elim (fun h₁ => (hl' x y h₁).1)
        (fun h₁ => le_trans (by omega) (hl x y h₁))

private theorem triangle_forced {es : Edges} {f : ℕ → Bool} (h : Safe f es)
    {a i : ℕ} (ha : a < i) (ht : triangle a i ⊆ es) : f i = f a ∧ f (i + 1) = f a := by
  have h₁ := ht (show (a, i) ∈ triangle a i by simp [triangle])
  have h₂ := ht (show (a, i + 1) ∈ triangle a i by simp [triangle])
  have h₃ := ht (show (i, i + 1) ∈ triangle a i by simp [triangle])
  by_cases hi : f i = f a
  · refine ⟨hi, by_contra fun hn => ?_⟩
    have : a = i := h ⟨.inr h₂, Ne.symm hn⟩ ⟨.inr h₃, hi ▸ Ne.symm hn⟩
    omega
  by_cases hk : f (i + 1) = f a
  · have : a = i + 1 := h ⟨.inr h₁, Ne.symm hi⟩ ⟨.inl h₃, by rw [hk]; exact Ne.symm hi⟩
    omega
  have : i = i + 1 := h ⟨.inl h₁, hi⟩ ⟨.inl h₂, hk⟩
  omega

private theorem restrict_cut {j : ℕ} {ts : Tests} {f : ℕ → Bool} (h : Fits j ts)
    (hs : Safe f (network j ts)) : Holds f ts ∧
      ∀ b, (∀ x < j, f x = b) → ∀ x < j + 6 * ts.length, f x = b := by
  induction ts generalizing j with
  | nil => simp [Holds]
  | cons t ts ih =>
    obtain ⟨a, b, z⟩ := t
    obtain ⟨ha, hb, hz⟩ := h (a, b, z) (by simp)
    dsimp only at ha hb hz
    rw [network] at hs
    have hw : Safe f (wires j a b z) := fun _ _ _ h₁ h₂ =>
      hs (cross_append.mpr (.inl h₁)) (cross_append.mpr (.inl h₂))
    obtain ⟨ht, hc⟩ := ih (j := j + 6) (by
      intro t h₁
      have := h t (List.mem_cons_of_mem _ h₁)
      omega) (fun _ _ _ h₁ h₂ => hs (cross_append.mpr (.inr h₁)) (cross_append.mpr (.inr h₂)))
    have hx := triangle_forced hw ha (by intro e he; simp [wires, he])
    have hy := triangle_forced hw (show b < j + 2 by omega) (by intro e he; simp [wires, he])
    have hv := triangle_forced hw (show z < j + 4 by omega) (by intro e he; simp [wires, he])
    constructor
    · intro t hm
      rcases List.mem_cons.mp hm with rfl | hm
      · dsimp only
        by_contra! hn
        have eq : j = j + 2 := @hw (j + 4) _ _
          ⟨.inr (by simp [wires]), by rw [hx.1, hv.1]; exact hn.1.symm⟩
          ⟨.inr (by simp [wires]), by rw [hy.1, hv.1]; exact hn.2.symm⟩
        omega
      · exact ht t hm
    · intro d hd x hxl
      apply hc d _ x (by rw [List.length_cons] at hxl; omega)
      intro y hyl
      by_cases hj : y < j
      · exact hd y hj
      have : y = j ∨ y = j + 1 ∨ y = j + 2 ∨ y = j + 3 ∨ y = j + 4 ∨ y = j + 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hx, hy, hv, hd a ha, hd b hb, hd z hz]

/-! ### Selecting colors -/

private def base (v : ℕ) := 2 + 3 * v

private def chooseTests (x : ℕ) : Tests :=
  [(0, 1, x), (0, 1, x + 1), (0, 1, x + 2), (x + 1, x + 2, x)]

private def differTests (x y : ℕ) : Tests :=
  [(x, y, 1), (x + 1, y + 1, 0), (x + 2, y + 2, 0)]

private def tests (n : ℕ) (es : Edges) : Tests :=
  (List.range n).flatMap (fun i => chooseTests (base i)) ++
    es.flatMap (fun e => differTests (base e.1) (base e.2))

private def instanceOf (n : ℕ) (es : Edges) : MatchingCutInstance :=
  (base n + 6 * (tests n es).length, network (base n) (tests n es))

private theorem tests_fit {n : ℕ} {es : Edges} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    Fits (base n) (tests n es) := by
  intro t ht
  rcases List.mem_append.mp ht with hv | he
  · obtain ⟨v, hv, ht⟩ := List.mem_flatMap.mp hv
    rw [List.mem_range] at hv
    simp only [chooseTests, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> dsimp [base] <;> omega
  · obtain ⟨e, he, ht⟩ := List.mem_flatMap.mp he
    have := h e he
    simp only [differTests, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> dsimp [base] <;> omega

private def signals (c : ℕ → Fin 3) (k : ℕ) : Bool :=
  if k < 2 then decide (k = 1) else
    let d := k - 2
    let i := c (d / 3)
    if d % 3 = 0 then decide (i ≠ 0) else decide (i.val = d % 3)

private theorem signals_hold {n : ℕ} {es : Edges} {c : ℕ → Fin 3} (h : ColProper c es) :
    Holds (signals c) (tests n es) := by
  have sig (v : ℕ) : signals c (base v) = decide (c v ≠ 0) ∧
      signals c (base v + 1) = decide (c v = 1) ∧
      signals c (base v + 2) = decide (c v = 2) := by
    unfold signals base
    simp only [show ¬2 + 3 * v < 2 by omega, show ¬2 + 3 * v + 1 < 2 by omega,
      show ¬2 + 3 * v + 2 < 2 by omega, ite_false,
      show (2 + 3 * v - 2) / 3 = v by omega, show (2 + 3 * v + 1 - 2) / 3 = v by omega,
      show (2 + 3 * v + 2 - 2) / 3 = v by omega, show (2 + 3 * v - 2) % 3 = 0 by omega,
      show (2 + 3 * v + 1 - 2) % 3 = 1 by omega, show (2 + 3 * v + 2 - 2) % 3 = 2 by omega]
    generalize c v = i
    revert i
    decide
  intro t ht
  rcases List.mem_append.mp ht with hv | he
  · obtain ⟨v, -, ht⟩ := List.mem_flatMap.mp hv
    have H : Holds (signals c) (chooseTests (base v)) := by
      simp only [Holds, chooseTests, List.forall_mem_cons, List.not_mem_nil,
        false_implies, implies_true, and_true, (sig v).1, (sig v).2.1, (sig v).2.2,
        show signals c 0 = false from rfl, show signals c 1 = true from rfl]
      generalize c v = i
      revert i
      decide
    exact H _ ht
  · obtain ⟨⟨u, v⟩, he, ht⟩ := List.mem_flatMap.mp he
    have H : Holds (signals c) (differTests (base u) (base v)) := by
      have hne : c u ≠ c v := h (u, v) he
      simp only [Holds, differTests, List.forall_mem_cons, List.not_mem_nil,
        false_implies, implies_true, and_true, (sig u).1, (sig u).2.1, (sig u).2.2,
        (sig v).1, (sig v).2.1, (sig v).2.2]
      simp [show signals c 0 = false from rfl, show signals c 1 = true from rfl]
      grind
    exact H _ ht

private def readColor (f : ℕ → Bool) (v : ℕ) : Fin 3 :=
  if f (base v) = f 0 then 0 else if f (base v + 1) = f 1 then 1 else 2

private theorem read_proper {n : ℕ} {es : Edges} {f : ℕ → Bool}
    (h : Holds f (tests n es)) (hd : f 0 ≠ f 1)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : ColProper (readColor f) es := by
  have select (v : ℕ) (hv : v < n) :
      (readColor f v = 0 → f (base v) = f 0) ∧
      (readColor f v = 1 → f (base v + 1) = f 1) ∧
      (readColor f v = 2 → f (base v + 2) = f 1) := by
    have H : Holds f (chooseTests (base v)) := fun _ ht => h _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, ht⟩))
    simp [Holds, chooseTests] at H
    unfold readColor
    split_ifs <;> simp_all
    grind
  rintro ⟨u, v⟩ he
  obtain ⟨hu, hv⟩ := hb (u, v) he
  have H : Holds f (differTests (base u) (base v)) := fun _ ht => h _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨(u, v), he, ht⟩))
  simp [Holds, differTests] at H
  have su := select u hu
  have sv := select v hv
  change readColor f u ≠ readColor f v
  intro eq
  have : readColor f u = 0 ∨ readColor f u = 1 ∨ readColor f u = 2 := by omega
  grind

private theorem anchors {n : ℕ} {es : Edges} {f : ℕ → Bool}
    (h : Holds f (tests n es)) (he : f 0 = f 1) : ∀ x < base n, f x = f 0 := by
  intro x hx
  by_cases h₂ : x < 2
  · rcases show x = 0 ∨ x = 1 by omega with rfl | rfl <;> simp [he]
  let v := (x - 2) / 3
  have hv : v < n := by unfold base at hx; dsimp [v]; omega
  have H : Holds f (chooseTests (base v)) := fun _ ht => h _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, ht⟩))
  have hx' : x = base v ∨ x = base v + 1 ∨ x = base v + 2 := by dsimp [base, v]; omega
  simp [Holds, chooseTests, he] at H
  grind

private theorem cut_correct {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    matchingCutDec (bitEncode (instanceOf n es)) = col3Dec (encodeE n es) := by
  have endpoints : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hf := tests_fit endpoints
  obtain ⟨hn, hm⟩ := net_bounds hf
  let N := base n + 6 * (tests n es).length
  let E := network (base n) (tests n es)
  have bounds (e) (he : e ∈ E) : e.1 < N ∧ e.2 < N :=
    ⟨lt_trans (hm e he).1 (hm e he).2.2, (hm e he).2.2⟩
  have hw : WellFormed (instanceOf n es) := by
    refine ⟨hn, fun e he => ⟨(bounds e he).1, (bounds e he).2, (hm e he).1.ne, fun hr => ?_⟩⟩
    exact (hm e he).1.not_ge (hm (e.2, e.1) hr).1.le
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  simp only [matchingCutDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  change (∃ f, IsDecomposition (edgeGraph N E) f) ↔ _
  constructor
  · rintro ⟨g, ⟨p, hp⟩, ⟨q, hq⟩, hg⟩
    let f (x : ℕ) := if h : x < N then g ⟨x, h⟩ else false
    have fg (x : Fin N) : f x.val = g x := by simp [f]
    have hs : Safe f E := by
      intro x y w hy hw'
      have bd (a b) (hc : Cross f E a b) : a < N ∧ b < N := by
        rcases hc.1 with h₁ | h₁
        · exact bounds _ h₁
        · exact (bounds _ h₁).symm
      obtain ⟨hx, hy'⟩ := bd _ _ hy
      have hw'' := (bd _ _ hw').2
      have hne : g ⟨y, hy'⟩ ≠ g ⟨x, hx⟩ := by rw [← fg, ← fg]; exact hy.2
      have hne' : g ⟨w, hw''⟩ ≠ g ⟨x, hx⟩ := by rw [← fg, ← fg]; exact hw'.2
      exact congrArg Fin.val (hg ⟨x, hx⟩ ⟨y, hy'⟩ ⟨w, hw''⟩
        ⟨fun eq => hne (congrArg g eq.symm), hy.1⟩
        ⟨fun eq => hne' (congrArg g eq.symm), hw'.1⟩ hne hne')
    obtain ⟨ht, hc⟩ := restrict_cut hf hs
    refine ⟨endpoints, readColor f, read_proper ht ?_ endpoints⟩
    intro eq
    have mono := hc (f 0) (anchors ht eq)
    have bad := (mono p p.isLt).trans (mono q q.isLt).symm
    simp [fg, hp, hq] at bad
  · rintro ⟨-, c, hc⟩
    obtain ⟨f, old, hs, -⟩ := extend_cut hf (signals c) (signals_hold hc)
    have h₁ : 1 < base n := by unfold base; omega
    refine ⟨fun x => f x, ⟨⟨1, by dsimp [N]; omega⟩, old 1 h₁⟩,
      ⟨⟨0, by dsimp [N]; omega⟩, old 0 (by omega)⟩, ?_⟩
    intro x y w hy hw' hne hne'
    exact Fin.ext (@hs x y w ⟨hy.2, hne⟩ ⟨hw'.2, hne'⟩)

/-! ### Writing one group of constraints in polynomial time

We reuse `GraphColoring.Transducer.convF` as a numbering machine. Its output for each unary
edge `(u, v)` contains six binary pairs, starting with `(u, i)` and ending with `(i + 2, v)`;
`i` advances by three. A second copy running on dummy edges provides the fresh labels `j`.
The following rules build a fixed output from these four fields. The bound in `Writes` charges
the output to the input frames consumed, even on malformed streams, for use with bounded iteration.
-/

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.ClosestBinarySucc (incBits incBits_encodeNat)
open GraphColoring.Hardness (gadget gad convF_encodeE)
open GraphColoring.Transducer (convF isPolyTime_convF)

private theorem poly_iter {f : Bits → Bits} (hf : IsPolyTime f) (n : ℕ) :
    IsPolyTime f^[n] := by
  induction n with
  | zero => exact ⟨Turing.idComputableInPolyTime bitEncode⟩
  | succ n ih => exact hf.comp ih

private theorem inc_poly : IsPolyTime incBits := by
  let step (carry b : Bool) := (carry && b, [b != carry])
  let stop (carry : Bool) := if carry then [true] else []
  have scan_eq (s : Bits) (c : Bool) : scan step stop c s = if c then incBits s else s := by
    induction s generalizing c with
    | nil => cases c <;> rfl
    | cons b s ih => cases c <;> cases b <;> simp [step, scan, ih, incBits]
  have eq : scan step stop true = incBits := funext fun s => scan_eq s true
  rw [← eq]
  exact polyScan _ _ _

private def charge (s : Bits) := s.length - (afterFrame^[6] s).length

private structure Row where
  u : ℕ
  v : ℕ
  i : ℕ
  j : ℕ

private def Writes {α : Type} [BitstringEncoding α] (F : Row → α) : Prop :=
  ∃ (w : Bits → Bits → Bits) (k : ℕ),
    (∀ {x y : Bits → Bits}, IsPolyTime x → IsPolyTime y → IsPolyTime (fun s => w (x s) (y s))) ∧
    (∀ x y, (w x y).length ≤ k * (charge x + charge y + 1)) ∧
    ∀ (r : Row) (xs ys : Edges), w (bitEncode (gadget r.u r.v r.i ++ xs))
      (bitEncode (gadget 0 0 r.j ++ ys)) = bitEncode (F r)

private theorem Writes.fixed {α : Type} [BitstringEncoding α] (a : α) : Writes (fun _ => a) := by
  refine ⟨fun _ _ => bitEncode a, (bitEncode a).length, fun _ _ => polyConst _, ?_,
    fun _ _ _ => rfl⟩
  intro x y
  dsimp only
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem Writes.join {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {F : Row → α} {G : Row → β} {H : Row → γ}
    (hF : Writes F) (hG : Writes G) (frame : Bool)
    (eq : ∀ r, bitEncode (H r) = (if frame then delimit (bitEncode (F r)) else bitEncode (F r)) ++
      bitEncode (G r)) : Writes H := by
  obtain ⟨w, k, pw, bw, hw⟩ := hF
  obtain ⟨v, l, pv, bv, hv⟩ := hG
  refine ⟨fun x y => (if frame then delimit (w x y) else w x y) ++ v x y, 2 * k + l + 1,
    ?_, ?_, ?_⟩
  · intro x y hx hy
    cases frame
    · exact polyAppend (pw hx hy) (pv hx hy)
    · exact polyPack (pw hx hy) (pv hx hy)
  · intro x y
    have := bw x y
    have := bv x y
    rw [List.length_append, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    cases frame <;> simp only [Bool.false_eq_true, ite_false, ite_true, length_delimit] <;> omega
  · intro r xs ys
    dsimp only
    rw [eq, hw, hv]

private theorem Writes.pair {a b : Row → ℕ} (ha : Writes a) (hb : Writes b) :
    Writes (fun r => (a r, b r)) := ha.join hb true fun _ => rfl

private theorem Writes.cons {a : Row → ℕ × ℕ} {b : Row → Edges} (ha : Writes a) (hb : Writes b) :
    Writes (fun r => a r :: b r) := ha.join hb true fun _ => bitEncode_cons _ _

private theorem Writes.append {a b : Row → Edges} (ha : Writes a) (hb : Writes b) :
    Writes (fun r => a r ++ b r) :=
  ha.join hb false fun _ => by simp [bitEncode_eq_flatMap]

private theorem Writes.offset {a : Row → ℕ} (ha : Writes a) (d : ℕ) :
    Writes (fun r => a r + d) := by
  induction d with
  | zero => exact ha
  | succ d ih =>
    obtain ⟨w, k, pw, bw, hw⟩ := ih
    refine ⟨fun x y => incBits (w x y), k + 1, fun hx hy => (pw hx hy).comp inc_poly, ?_, ?_⟩
    · have len (s : Bits) : (incBits s).length ≤ s.length + 1 := by
        induction s with
        | nil => exact le_rfl
        | cons b s ih => cases b <;> simp [incBits]; omega
      intro x y
      have := bw x y
      have := len (w x y)
      dsimp only
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · intro r xs ys
      dsimp only
      rw [hw, BinaryNatEncoding.bitEncode_nat, incBits_encodeNat]
      rfl

private theorem Writes.tri {a j : Row → ℕ} (ha : Writes a) (hj : Writes j) :
    Writes (fun r => triangle (a r) (j r)) :=
  (ha.pair hj).cons ((ha.pair (hj.offset 1)).cons
    ((hj.pair (hj.offset 1)).cons (.fixed [])))

private theorem Writes.net {a b z j : Row → ℕ} {ts : Row → Tests}
    (ha : Writes a) (hb : Writes b) (hz : Writes z) (hj : Writes j)
    (ht : Writes (fun r => network (j r + 6) (ts r))) :
    Writes (fun r => network (j r) ((a r, b r, z r) :: ts r)) := by
  simp only [network, wires]
  exact ((((ha.tri hj).append (hb.tri (hj.offset 2))).append (hz.tri (hj.offset 4))).append
    ((hj.pair (hj.offset 4)).cons (((hj.offset 2).pair (hj.offset 4)).cons (.fixed [])))).append ht

private theorem charge_bound (s : Bits) :
    (firstFrame s).length ≤ charge s ∧ (firstFrame (afterFrame^[5] s)).length ≤ charge s := by
  have h (n : ℕ) := length_frames (afterFrame^[n] s)
  have h₀ := length_frames s
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  have h₅ := h 5
  simp only [charge, Function.iterate_succ_apply', Function.iterate_zero_apply] at *
  omega

private theorem write_fields : Writes Row.u ∧ Writes Row.v ∧ Writes Row.i ∧ Writes Row.j := by
  have len (s : Bits) : (firstFrame s).length ≤ s.length := by have := length_frames s; omega
  have decode (a b : ℕ) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  refine ⟨⟨fun x _ => firstFrame (firstFrame x), 1,
      fun hx _ => (hx.comp polyFirstFrame).comp polyFirstFrame, ?_, ?_⟩,
    ⟨fun x _ => afterFrame (firstFrame (afterFrame^[5] x)), 1,
      fun hx _ => ((hx.comp (poly_iter polyAfterFrame 5)).comp polyFirstFrame).comp polyAfterFrame,
      ?_, ?_⟩,
    ⟨fun x _ => afterFrame (firstFrame x), 1,
      fun hx _ => (hx.comp polyFirstFrame).comp polyAfterFrame, ?_, ?_⟩,
    ⟨fun _ y => afterFrame (firstFrame y), 1,
      fun _ hy => (hy.comp polyFirstFrame).comp polyAfterFrame, ?_, ?_⟩⟩
  all_goals first
    | (intro r xs ys; simp only [gadget, List.cons_append, List.nil_append, bitEncode_cons,
        decode, Function.iterate_succ_apply, Function.iterate_zero_apply, firstFrame_delimit,
        afterFrame_delimit])
    | (intro x y; rw [Nat.one_mul]; have := charge_bound x; have := charge_bound y;
        (first | apply le_trans (len _) | apply le_trans (length_afterFrame_le _)); omega)

private def rowTests (vertex : Bool) (r : Row) : Tests :=
  if vertex then chooseTests r.i else differTests r.u r.v

private theorem write_group (vertex : Bool) :
    Writes (fun r => network r.j (rowTests vertex r)) := by
  obtain ⟨hu, hv, hi, hj⟩ := write_fields
  cases vertex <;> simp only [rowTests, Bool.false_eq_true, ite_false, ite_true,
    chooseTests, differTests]
  all_goals
    repeat' first | assumption | apply Writes.net | apply Writes.offset | exact Writes.fixed _

/-! ### Iterating the writer

Each stream is framed a fixed number of extra times so the space freed by consuming its next
six pairs pays for all the copies the writer makes. A step appends to an unframed accumulator.
-/

private def state (p : ℕ) (x y out : Bits) : Bits :=
  delimit (delimit^[p] x) ++ (delimit (delimit^[p] y) ++ out)

private def step (p d : ℕ) (w : Bits → Bits → Bits) (s : Bits) : Bits :=
  let x := firstFrame^[p + 1] s
  let y := firstFrame^[p + 1] (afterFrame s)
  if x.isEmpty then s else
    state p (afterFrame^[6] x) (afterFrame^[6 * (d + 1)] y) (afterFrame (afterFrame s) ++ w x y)

private theorem state_poly (p : ℕ) {x y z : Bits → Bits}
    (hx : IsPolyTime x) (hy : IsPolyTime y) (hz : IsPolyTime z) :
    IsPolyTime (fun s => state p (x s) (y s) (z s)) :=
  polyPack (hx.comp (poly_iter polyDelimit p)) (polyPack (hy.comp (poly_iter polyDelimit p)) hz)

private theorem step_poly (p d : ℕ) {w : Bits → Bits → Bits}
    (h : ∀ {x y : Bits → Bits}, IsPolyTime x → IsPolyTime y → IsPolyTime (fun s => w (x s) (y s))) :
    IsPolyTime (step p d w) := by
  have hx := poly_iter polyFirstFrame (p + 1)
  have hy := polyAfterFrame.comp hx
  exact polyIte (hx.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime bitEncode⟩
    (state_poly p (hx.comp (poly_iter polyAfterFrame 6))
      (hy.comp (poly_iter polyAfterFrame (6 * (d + 1))))
      (polyAppend (polyAfterFrame.comp polyAfterFrame) (h hx hy)))

private theorem state_length (p : ℕ) (x y z : Bits) :
    (state p x y z).length + 2 = 2 ^ (p + 1) * (x.length + y.length + 2) + z.length := by
  have pad (s : Bits) (n : ℕ) : (delimit^[n] s).length + 1 = 2 ^ n * (s.length + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', length_delimit, pow_succ', Nat.mul_assoc, ← ih]
      omega
  have hx := pad x (p + 1)
  have hy := pad y (p + 1)
  rw [Function.iterate_succ_apply'] at hx hy
  simp only [state, List.length_append, Nat.mul_add, Nat.mul_one, Nat.mul_two] at hx hy ⊢
  omega

private theorem step_length {k p : ℕ} (hk : k ≤ 2 ^ (p + 1)) (d : ℕ) {w : Bits → Bits → Bits}
    (h : ∀ x y, (w x y).length ≤ k * (charge x + charge y + 1)) (s : Bits) :
    (step p d w s).length ≤ s.length + (2 ^ (p + 1) * 3) := by
  have read (t : Bits) (n : ℕ) : 2 ^ n * (firstFrame^[n] t).length ≤ t.length := by
    induction n generalizing t with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply, pow_succ', Nat.mul_assoc]
      have := ih (firstFrame t)
      have := length_frames t
      omega
  have fieldBound (t : Bits) :
      2 ^ (p + 1) * (firstFrame^[p + 1] t).length + (afterFrame t).length ≤ t.length := by
    rw [Function.iterate_succ_apply, pow_succ', Nat.mul_assoc]
    have := read (firstFrame t) p
    have := length_frames t
    omega
  have skip (t : Bits) (n : ℕ) : (afterFrame^[n] t).length ≤ t.length := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact (length_afterFrame_le _).trans ih
  have pay (t : Bits) (a : ℕ) :
      2 ^ (p + 1) * (afterFrame^[6 * (a + 1)] t).length + 2 ^ (p + 1) * charge t ≤
        2 ^ (p + 1) * t.length := by
    rw [← Nat.mul_add, Nat.mul_add 6, Nat.mul_one, Function.iterate_add_apply]
    apply Nat.mul_le_mul_left
    have := skip (afterFrame^[6] t) (6 * a)
    have := skip t 6
    unfold charge
    omega
  let x := firstFrame^[p + 1] s
  let y := firstFrame^[p + 1] (afterFrame s)
  have h₁ : 2 ^ (p + 1) * x.length + (afterFrame s).length ≤ s.length := fieldBound s
  have h₂ : 2 ^ (p + 1) * y.length + (afterFrame (afterFrame s)).length ≤ (afterFrame s).length :=
    fieldBound _
  have h₃ := pay x 0
  have h₄ := pay y d
  have h₅ := (h x y).trans (Nat.mul_le_mul_right _ hk)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at h₅
  change (if x.isEmpty then s else state p (afterFrame^[6] x) (afterFrame^[6 * (d + 1)] y)
    (afterFrame (afterFrame s) ++ w x y)).length ≤ _
  split
  · omega
  · have hl := state_length p (afterFrame^[6] x) (afterFrame^[6 * (d + 1)] y)
      (afterFrame (afterFrame s) ++ w x y)
    rw [Nat.mul_add (2 ^ (p + 1)), Nat.mul_add (2 ^ (p + 1)), List.length_append] at hl
    change 2 ^ (p + 1) * (afterFrame^[6] x).length + 2 ^ (p + 1) * charge x ≤
      2 ^ (p + 1) * x.length at h₃
    omega

private theorem step_state (p d : ℕ) (w : Bits → Bits → Bits) (x y z : Bits) :
    step p d w (state p x y z) = if x.isEmpty then state p x y z else
      state p (afterFrame^[6] x) (afterFrame^[6 * (d + 1)] y) (z ++ w x y) := by
  have unpad (s : Bits) : firstFrame^[p] (delimit^[p] s) = s := by
    have hinv : Function.LeftInverse firstFrame delimit := fun a => by
      simpa using firstFrame_delimit a []
    exact hinv.iterate p s
  simp only [step, state, Function.iterate_succ_apply firstFrame p, afterFrame_delimit,
    firstFrame_delimit, unpad]

private def groups (vertex : Bool) : ℕ → Edges → Tests
  | _, [] => []
  | i, (u, v) :: es => rowTests vertex ⟨u, v, i, 0⟩ ++ groups vertex (i + 3) es

-- Four constraints per vertex or three per edge; each takes two groups of three fresh labels.
private def extra (vertex : Bool) : ℕ := if vertex then 7 else 5

private def blanks (n : ℕ) : Edges := List.replicate n (0, 0)

private theorem skip_blanks (m n j : ℕ) :
    afterFrame^[6 * m] (bitEncode (gad j (blanks (m + n)))) =
      bitEncode (gad (j + 3 * m) (blanks n)) := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, Nat.mul_succ, Function.iterate_add_apply,
      show blanks (m + n + 1) = (0, 0) :: blanks (m + n) from List.replicate_succ, gad]
    have dropSix (a b i : ℕ) (xs : Edges) :
        afterFrame^[6] (bitEncode (gadget a b i ++ xs)) = bitEncode xs := by
      simp only [gadget, List.cons_append, List.nil_append, bitEncode_cons,
        Function.iterate_succ_apply, Function.iterate_zero_apply, afterFrame_delimit]
    rw [dropSix, ih, show j + 3 + 3 * m = j + 3 * (m + 1) by omega]

private theorem network_append (j : ℕ) (s t : Tests) :
    network j (s ++ t) = network j s ++ network (j + 6 * s.length) t := by
  induction s generalizing j with
  | nil => simp [network]
  | cons x s ih =>
    obtain ⟨a, b, z⟩ := x
    rw [List.cons_append, network, network, ih, List.append_assoc, List.length_cons,
      show j + 6 + 6 * s.length = j + 6 * (s.length + 1) by omega]

private def feed (vertex : Bool) (p i j : ℕ) (es : Edges) (z : Bits) :=
  state p (bitEncode (gad i es)) (bitEncode (gad j (blanks ((extra vertex + 1) * es.length)))) z

private theorem run_writer (vertex : Bool) (p : ℕ) {w : Bits → Bits → Bits}
    (hw : ∀ (r : Row) (xs ys : Edges), w (bitEncode (gadget r.u r.v r.i ++ xs))
      (bitEncode (gadget 0 0 r.j ++ ys)) = bitEncode (network r.j (rowTests vertex r)))
    (i j : ℕ) (es : Edges) (z : Bits) (fuel : ℕ) (hf : es.length ≤ fuel) :
    (step p (extra vertex) w)^[fuel] (feed vertex p i j es z) =
      state p [] [] (z ++ bitEncode (network j (groups vertex i es))) := by
  induction es generalizing i j fuel z with
  | nil =>
    have fixed : step p (extra vertex) w (state p [] [] z) = state p [] [] z :=
      step_state p _ _ [] [] z
    simpa only [groups, network, feed, List.length_nil, Nat.mul_zero, blanks,
      List.replicate_zero, gad, show bitEncode ([] : Edges) = [] from rfl, List.append_nil] using
      Function.iterate_fixed fixed fuel
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      rw [Function.iterate_succ_apply]
      let m := extra vertex + 1
      let n := m * es.length
      have bl : blanks (m * ((u, v) :: es).length) = blanks (m + n) := by
        rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
      have emit : w (bitEncode (gad i ((u, v) :: es))) (bitEncode (gad j (blanks (m + n)))) =
          bitEncode (network j (rowTests vertex ⟨u, v, i, 0⟩)) := by
        rw [show m + n = extra vertex + n + 1 by dsimp [m]; omega,
          show blanks (extra vertex + n + 1) = (0, 0) :: blanks (extra vertex + n) from
            List.replicate_succ, gad, gad]
        exact hw ⟨u, v, i, j⟩ _ _
      have nonempty : (bitEncode (gad i ((u, v) :: es))).isEmpty = false := by
        have nz : delimit (bitEncode (u, i)) ≠ [] := by
          intro h
          have := length_delimit (bitEncode (u, i))
          rw [h, List.length_nil] at this
          omega
        simp [gad, gadget, bitEncode_cons, nz]
      have rest : afterFrame^[6] (bitEncode (gad i ((u, v) :: es))) =
          bitEncode (gad (i + 3) es) := by
        simp only [gad, gadget, List.cons_append, List.nil_append, bitEncode_cons,
          Function.iterate_succ_apply, Function.iterate_zero_apply, afterFrame_delimit]
      unfold feed
      rw [bl, step_state, nonempty, ite_eq_right (by decide : ¬false = true), emit, rest,
        skip_blanks m n]
      change (step p (extra vertex) w)^[fuel] (feed vertex p (i + 3) (j + 3 * m) es
        (z ++ bitEncode (network j (rowTests vertex ⟨u, v, i, 0⟩)))) = _
      rw [ih (i + 3) (j + 3 * m) _ fuel (by simpa using hf), groups, network_append]
      have count : 6 * (rowTests vertex ⟨u, v, i, 0⟩).length = 3 * m := by
        cases vertex <;> rfl
      rw [count, List.append_assoc]
      simp only [bitEncode_eq_flatMap, List.flatMap_append]

/-! ### From a unary graph to the canonical encoding -/

-- The implementing map is total on raw words. We specify its output only on graph encodings,
-- since `reduceCol_range` puts every output of the first reduction in that set.
private def Streams (F : ℕ → Edges → Bits) : Prop :=
  ∃ t : Bits → Bits, IsPolyTime t ∧ ∀ n es, t (encodeE n es) = F n es

private theorem Streams.append {F G : ℕ → Edges → Bits} (hf : Streams F) (hg : Streams G) :
    Streams (fun n es => F n es ++ G n es) := by
  obtain ⟨f, pf, h₁⟩ := hf
  obtain ⟨g, pg, h₂⟩ := hg
  exact ⟨_, polyAppend pf pg, fun n es => by simp only [h₁, h₂]⟩

private theorem Streams.number {i : ℕ → Edges → ℕ} {e : ℕ → Edges → Edges}
    (h : Streams (fun n es => encodeE (i n es) (e n es))) :
    Streams (fun n es => bitEncode (gad (i n es) (e n es))) ∧
    Streams (fun n es => delimit (bitEncode (i n es + 3 * (e n es).length))) := by
  obtain ⟨t, pt, ht⟩ := h
  have out (n es) : convF (t (encodeE n es)) = delimit (bitEncode (i n es + 3 * (e n es).length)) ++
      (delimit (bitEncode (gad (i n es) (e n es))) ++ bitEncode (3 : ℕ)) := by
    rw [ht, convF_encodeE]; rfl
  refine ⟨⟨_, ((pt.comp isPolyTime_convF).comp polyAfterFrame).comp polyFirstFrame, ?_⟩,
    ⟨_, ((pt.comp isPolyTime_convF).comp polyFirstFrame).comp polyDelimit, ?_⟩⟩ <;>
    intro n es <;> simp only [Function.comp_apply, out, firstFrame_delimit, afterFrame_delimit]

private theorem Streams.groups {i j : ℕ → Edges → ℕ} {e : ℕ → Edges → Edges} (vertex : Bool)
    (h₁ : Streams (fun n es => bitEncode (gad (i n es) (e n es))))
    (h₂ : Streams (fun n es => bitEncode (gad (j n es)
      (blanks ((extra vertex + 1) * (e n es).length))))) :
    Streams (fun n es => bitEncode (network (j n es) (groups vertex (i n es) (e n es)))) := by
  obtain ⟨x, px, hx⟩ := h₁
  obtain ⟨y, py, hy⟩ := h₂
  obtain ⟨w, k, pw, bw, hw⟩ := write_group vertex
  let p := k.log2
  have hi := state_poly p px py (polyConst [])
  have hloop := (step_poly p (extra vertex) pw).iterate (3 * (2 ^ (p + 1) * 3)) (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have hk : k ≤ 2 ^ (p + 1) := Nat.lt_log2_self.le
    have := step_length hk (extra vertex) bw s
    omega)
  refine ⟨_, ((hi.comp hloop).comp polyAfterFrame).comp polyAfterFrame, ?_⟩
  intro n es
  let a := e n es
  have enough : a.length ≤ (bitEncode (feed vertex p (i n es) (j n es) a [])).length + 1 := by
    have hg (b : Edges) (l : ℕ) : b.length ≤ (gad l b).length := by
      induction b generalizing l with
      | nil => simp
      | cons z b ih =>
        obtain ⟨u, v⟩ := z
        have := ih (l + 3)
        simp [gad, gadget]; omega
    have bound := (hg a (i n es)).trans
      (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le (bitDecode_bitEncode _))
    have len := state_length p (bitEncode (gad (i n es) a))
      (bitEncode (gad (j n es) (blanks ((extra vertex + 1) * a.length)))) []
    have le (v : ℕ) : v ≤ 2 ^ (p + 1) * v := Nat.le_mul_of_pos_left _ (by positivity)
    rw [length_bitEncode_bits]
    unfold feed
    have := le ((bitEncode (gad (i n es) a)).length +
      (bitEncode (gad (j n es) (blanks ((extra vertex + 1) * a.length)))).length + 2)
    omega
  simp only [Function.comp_apply, hx, hy]
  erw [run_writer vertex p hw (i n es) (j n es) a [] _ enough]
  simp only [state, afterFrame_delimit, List.nil_append, a]

-- Replace each tick of the unary header by `k` copies of `b`, discard the separator, then
-- transform the edge bits one by one. This makes both the data and the numbering inputs.
private theorem stream_scan (a : Bits) (k : ℕ) (b : Bool) (f : Bool → Bits) :
    Streams (fun n es => a ++ (List.replicate (k * n) b ++ (edgeBits es).flatMap f)) := by
  let act (head t : Bool) : Bool × Bits := if head then
    (t, if t then List.replicate k b else []) else (false, f t)
  let run := scan act (fun _ => [])
  have body (s : Bits) : run false s = s.flatMap f := by
    induction s with
    | nil => rfl
    | cons t s ih => simp [run, scan, act, show scan act (fun _ => []) false s = _ from ih]
  refine ⟨_, polyAppend (polyConst a) (polyScan act (fun _ => []) true), ?_⟩
  intro n es
  rw [encodeE_eq]
  congr 1
  induction n with
  | zero => simpa [scan, act, run] using body (edgeBits es)
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan]
    change List.replicate k b ++ scan act (fun _ => []) true
      (List.replicate n true ++ false :: edgeBits es) = _
    rw [ih, Nat.mul_succ, Nat.add_comm, List.replicate_add, List.append_assoc]

private theorem blank_bits (m : ℕ) : edgeBits (blanks m) = List.replicate (2 * m) false := by
  change (List.replicate m ((0, 0) : ℕ × ℕ)).flatMap _ = _
  rw [List.flatMap_replicate, Nat.mul_comm]
  exact List.flatten_replicate_replicate (m := 2)

private theorem header (k : ℕ) : Streams (fun n _ => encodeE (2 + k * n) []) := by
  have h := stream_scan [true, true] k true (fun _ => [])
  obtain ⟨t, pt, ht⟩ := h
  refine ⟨_, polyAppend pt (polyConst [false]), ?_⟩
  intro n es
  simp only [ht]
  simp [encodeE_eq, List.replicate_add, HamVerify.edgeBits_nil]

private def scaled (es : Edges) : Edges := es.map fun e => (base e.1, base e.2)

private theorem stream_scaled : Streams (fun _ es => encodeE 0 (scaled es)) := by
  let f (b : Bool) := [true, true, b]
  have stretch (k : ℕ) : (List.replicate k true).flatMap f ++ [true, true] =
      List.replicate (base k) true := by
    rw [List.flatMap_replicate, show f true = List.replicate 3 true from rfl,
      List.flatten_replicate_replicate, show [true, true] = List.replicate 2 true from rfl,
      ← List.replicate_add, show k * 3 + 2 = base k by unfold base; omega]
  have expand (es : Edges) : (edgeBits es).flatMap f = edgeBits (scaled es) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨u, v⟩ := e
      change _ = edgeBits ((base u, base v) :: scaled es)
      rw [HamVerify.edgeBits_cons, HamVerify.edgeBits_cons, ← stretch, ← stretch]
      simp only [List.flatMap_append, List.flatMap_cons, ih, List.append_assoc]
      rfl
  simpa only [Nat.zero_mul, List.replicate_zero, List.nil_append, expand, encodeE_eq,
    List.singleton_append] using stream_scan [false] 0 true f

private theorem stream_clocks :
    Streams (fun n es => encodeE (2 + 27 * n) (blanks (6 * es.length))) := by
  let f (b : Bool) := if b then [] else List.replicate 6 false
  have ticks (es : Edges) :
      (edgeBits es).flatMap f = List.replicate (2 * (6 * es.length)) false := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨u, v⟩ := e
      rw [HamVerify.edgeBits_cons, List.length_cons,
        show 2 * (6 * (es.length + 1)) = 6 + (6 + 2 * (6 * es.length)) by omega]
      simp [f, List.replicate_add, List.flatMap_replicate, ← ih]
  have h := (header 27).append (stream_scan [] 0 true f)
  simpa only [Nat.zero_mul, List.replicate_zero, List.nil_append, ticks, encodeE_eq,
    HamVerify.edgeBits_nil, List.append_assoc, List.cons_append, blank_bits] using h

private theorem stream_vertices :
    Streams (fun n _ => bitEncode (network (base n) (groups true 2 (blanks n)))) := by
  have drop (bs : Bits) : bs.flatMap (fun _ => ([] : Bits)) = [] := by simp
  have data : Streams (fun n _ => encodeE 2 (blanks n)) := by
    simpa [encodeE_eq, blank_bits, drop] using stream_scan [true, true, false] 2 false (fun _ => [])
  have clock : Streams (fun n _ => encodeE (base n) (blanks (8 * n))) := by
    have h := (header 3).append (stream_scan [] 16 false (fun _ => []))
    simpa [base, encodeE_eq, HamVerify.edgeBits_nil, blank_bits, ← Nat.mul_assoc, drop] using h
  apply Streams.groups (i := fun _ _ => 2) (j := fun n _ => base n) (e := fun n _ => blanks n)
    true data.number.1
  simpa only [blanks, List.length_replicate, show extra true + 1 = 8 from rfl] using clock.number.1

private theorem groups_vertices (n i : ℕ) : groups true i (blanks n) =
    (List.range n).flatMap (fun v => chooseTests (i + 3 * v)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [show blanks (n + 1) = (0, 0) :: blanks n from List.replicate_succ, groups,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, ih]
    simp only [rowTests, ite_true, Nat.mul_zero, Nat.add_zero]
    congr 2
    funext v
    rw [show i + 3 + 3 * v = i + 3 * (v + 1) by omega]

private theorem groups_edges (es : Edges) (i : ℕ) : groups false i (scaled es) =
    es.flatMap (fun e => differTests (base e.1) (base e.2)) := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    change groups false i ((base e.1, base e.2) :: scaled es) = _
    rw [groups, ih, List.flatMap_cons]
    rfl

private theorem stream_instance : Streams (fun n es => bitEncode (instanceOf n es)) := by
  have he : Streams (fun n es =>
      bitEncode (network (2 + 27 * n) (groups false 0 (scaled es)))) := by
    apply Streams.groups (i := fun _ _ => 0) (j := fun n _ => 2 + 27 * n)
      (e := fun _ es => scaled es) false stream_scaled.number.1
    simpa only [scaled, List.length_map, show extra false + 1 = 6 from rfl] using
      stream_clocks.number.1
  obtain ⟨t, pt, ht⟩ := stream_clocks.number.2.append (stream_vertices.append he)
  refine ⟨t, pt, ?_⟩
  intro n es
  let vs := (List.range n).flatMap (fun v => chooseTests (base v))
  let ds := es.flatMap (fun e => differTests (base e.1) (base e.2))
  have lv : vs.length = 4 * n := by
    simp [vs, List.length_flatMap, chooseTests, List.map_const', List.sum_replicate, Nat.mul_comm]
  have ld : ds.length = 3 * es.length := by
    simp [ds, List.length_flatMap, differTests, List.map_const', List.sum_replicate, Nat.mul_comm]
  have start : base n + 6 * vs.length = 2 + 27 * n := by unfold base; omega
  have size : base n + 6 * (vs ++ ds).length =
      2 + 27 * n + 3 * (blanks (6 * es.length)).length := by
    rw [List.length_append, blanks, List.length_replicate]
    omega
  simp only [ht, groups_vertices, groups_edges]
  change _ = delimit (bitEncode (base n + 6 * (vs ++ ds).length)) ++
    bitEncode (network (base n) (vs ++ ds))
  rw [size, network_append, start]
  simp only [bitEncode_eq_flatMap, List.flatMap_append]
  rfl

/-- **SAT reduces to MATCHING CUT.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Chvátal (1984). -/
public theorem satDec_polyManyOneRed_matchingCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec matchingCutDec := by
  obtain ⟨t, pt, ht⟩ := stream_instance
  refine ⟨t ∘ reduceCol, isPolyTime_reduceCol.comp pt, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, ht, cut_correct hb]

end MetaMathlibExt.Complexity.NPComplete.MatchingCut

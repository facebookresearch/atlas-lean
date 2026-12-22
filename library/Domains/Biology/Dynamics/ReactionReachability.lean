/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReactionPair
public import MathlibExt.Dynamics.PolynomialNetworks.StochasticMassAction
public import Mathlib.Algebra.Group.Submonoid.Membership

/-!
# Firing sequences and reaction closure

Reachability is defined by actual single steps, not by membership in the reaction monoid.
The two descriptions agree because a composite can fire exactly when its factors can fire
in order. The rates enter only through their positive support.
-/

@[expose] public section

open MathlibExt.Biology.Dynamics.ComplexBalanced

namespace ReactionNetworkAlgebra

namespace ReactionPair

/-- A reaction fires from `x` to `z` if a common nonnegative surplus can be added to its
input and output to obtain `x` and `z`, respectively.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, §3, equations (3.2)–(3.4). -/
def Fires {S : Type*} (r : ReactionPair S) (x z : S → ℕ) : Prop :=
  ∃ d : S → ℕ, x = r.input + d ∧ z = r.output + d

/-- Firing requires enough input and leaves `x - input + output`; the subtraction is exact
under the enabling inequality.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, §3, equations (3.2)–(3.4). -/
theorem fires_iff {S : Type*} (r : ReactionPair S) (x z : S → ℕ) :
    r.Fires x z ↔ r.input ≤ x ∧ z = x - r.input + r.output := by
  constructor
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨fun i => Nat.le_add_right _ _, by funext i; simp [add_comm]⟩
  · rintro ⟨h, rfl⟩
    refine ⟨x - r.input, ?_, add_comm ..⟩
    funext i
    change x i = r.input i + (x i - r.input i)
    have hi : r.input i ≤ x i := h i
    omega

/-- The sum of two reactions fires from `x` to `z` iff the first fires from `x` to an
intermediate state from which the second fires to `z`.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Proposition 2.4 and Corollary 3.2. -/
theorem fires_mul {S : Type*} (r s : ReactionPair S) (x z : S → ℕ) :
    (r * s).Fires x z ↔ ∃ y, r.Fires x y ∧ s.Fires y z := by
  constructor
  · rintro ⟨d, rfl, rfl⟩
    let a := s.input - r.output + d
    let b := r.output - s.input + d
    refine ⟨r.output + a, ⟨a, ?_, rfl⟩, b, ?_, ?_⟩ <;> funext i
    · change (r.input i + (s.input i - r.output i)) + d i =
        r.input i + ((s.input i - r.output i) + d i)
      omega
    · change r.output i + ((s.input i - r.output i) + d i) =
        s.input i + ((r.output i - s.input i) + d i)
      omega
    · change (s.output i + (r.output i - s.input i)) + d i =
        s.output i + ((r.output i - s.input i) + d i)
      omega
  · rintro ⟨_, ⟨a, rfl, rfl⟩, ⟨b, hab, rfl⟩⟩
    refine ⟨fun i => min (a i) (b i), ?_, ?_⟩ <;> funext i <;>
      have h := congrFun hab i <;> change r.output i + a i = s.input i + b i at h
    · change r.input i + a i = (r.input i + (s.input i - r.output i)) + min (a i) (b i)
      omega
    · change s.output i + b i = (s.output i + (r.output i - s.input i)) + min (a i) (b i)
      omega

end ReactionPair

namespace Network

/-- The input-output pair attached to an indexed reaction of a network.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, §3. -/
def pair {S ρ : Type*} (N : ReactionNetwork S ρ) (j : ρ) : ReactionPair S := ⟨N.src j, N.prod j⟩

/-- All finite ordered sums of the network's reactions, including the empty sum.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, §2, preceding Definition 2.9. -/
def closure {S ρ : Type*} (N : ReactionNetwork S ρ)
    : Submonoid (ReactionPair S) := Submonoid.closure (Set.range (pair N))

/-- `x` leads to `z` if a finite sequence of enabled reactions carries `x` to `z`.
A single step consumes and produces the complexes of one indexed reaction with the same
surplus on both sides; a path of length zero is allowed.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, §3, preceding Lemma 3.3. -/
def Reaches {S ρ : Type*} (N : ReactionNetwork S ρ) : (S → ℕ) → (S → ℕ) → Prop :=
  Relation.ReflTransGen (fun x z => ∃ j, (pair N j).Fires x z)

/-- A list of reactions is active at `x` when each successive propensity is positive,
updating the state by the network's firing map before testing the tail.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, equation (3.4). -/
def Active {S ρ : Type*} (N : ReactionNetwork S ρ)
    (rate : ρ → (S → ℕ) → ℝ) : List ρ → (S → ℕ) → Prop
  | [], _ => True
  | j :: l, x => 0 < rate j x ∧ Active N rate l (N.fire j x)

/-- Under the positive-intensity iff enough-reactants condition, a specified list is active
at `x` iff `x` dominates the input of its ordered reaction sum.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, equation (3.2) and Corollary 3.2. -/
theorem active_iff {S ρ : Type*} (N : ReactionNetwork S ρ)
    (rate : ρ → (S → ℕ) → ℝ) (hr : ∀ j x, 0 < rate j x ↔ N.src j ≤ x)
    (l : List ρ) (x : S → ℕ) : Active N rate l x ↔ (l.map (pair N)).prod.input ≤ x := by
  induction l generalizing x with
  | nil => exact iff_of_true trivial (fun i => Nat.zero_le _)
  | cons j l ih =>
    rw [Active, hr, ih, List.map_cons, List.prod_cons, ReactionPair.input_mul_le_iff]
    apply and_congr_right
    intro h
    constructor <;> intro h' i <;> have he : N.src j i ≤ x i := h i <;> have ht := h' i
    · change (l.map (pair N)).prod.input i ≤ x i - N.src j i + N.prod j i at ht
      change ((l.map (pair N)).prod.input i : ℤ) ≤ x i + ((N.prod j i : ℤ) - N.src j i)
      omega
    · change ((l.map (pair N)).prod.input i : ℤ) ≤ x i + ((N.prod j i : ℤ) - N.src j i) at ht
      change (l.map (pair N)).prod.input i ≤ x i - N.src j i + N.prod j i
      omega

private theorem gen_mem {S ρ : Type*} (N : ReactionNetwork S ρ)
    (j : ρ) : pair N j ∈ closure N := Submonoid.subset_closure ⟨j, rfl⟩

private theorem selfFires {S : Type*} (r : ReactionPair S) : r.Fires r.input r.output :=
  ⟨0, by simp, by simp⟩

/-- A state leads to another iff some pair in the reaction closure fires between them. In
particular, this requires at least its input and shifts the state by its net gain.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Lemma 3.3. -/
theorem reaches_iff {S ρ : Type*} (N : ReactionNetwork S ρ)
    {x z : S → ℕ} : Reaches N x z ↔ ∃ r ∈ closure N, r.Fires x z := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨1, (closure N).one_mem, x, (zero_add x).symm, (zero_add x).symm⟩
    | tail _ hs ih =>
      obtain ⟨r, hr, hf⟩ := ih
      obtain ⟨j, hj⟩ := hs
      exact ⟨r * pair N j, (closure N).mul_mem hr (gen_mem N j),
        (ReactionPair.fires_mul ..).mpr ⟨_, hf, hj⟩⟩
  · rintro ⟨r, hr, hf⟩
    change r ∈ Submonoid.closure _ at hr
    induction hr using Submonoid.closure_induction generalizing x z with
    | mem a ha => obtain ⟨j, rfl⟩ := ha; exact .single ⟨j, hf⟩
    | one => obtain ⟨d, rfl, rfl⟩ := hf; exact .refl
    | mul a b _ _ ha hb =>
      obtain ⟨y, h₁, h₂⟩ := (ReactionPair.fires_mul ..).mp hf
      exact (ha h₁).trans (hb h₂)

/-- Under exact propensity support, reachability by positive-rate jumps of the network's
firing map is equivalent to a closure pair whose input is available and whose firing gives
precisely the target count vector.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, equation (3.2) and Lemma 3.3. -/
theorem positive_steps_iff {S ρ : Type*} (N : ReactionNetwork S ρ)
    (rate : ρ → (S → ℕ) → ℝ) (hr : ∀ j x, 0 < rate j x ↔ N.src j ≤ x) (x z : S → ℕ) :
    Relation.ReflTransGen (fun a b => ∃ j, 0 < rate j a ∧ b = N.fire j a) x z ↔
      ∃ r ∈ closure N, r.input ≤ x ∧ z = x - r.input + r.output := by
  have he (a b : S → ℕ) : (∃ j, 0 < rate j a ∧ b = N.fire j a) ↔
      ∃ j, (pair N j).Fires a b := by
    apply exists_congr
    intro j
    rw [ReactionPair.fires_iff, hr]
    rfl
  have eq := funext fun a => funext fun b => propext (he a b)
  rw [eq]
  simpa only [ReactionPair.fires_iff, Reaches] using (reaches_iff N (x := x) (z := z))

/-- Equal reaction closures give identical reachable sets from every initial state.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Corollary 3.4. -/
theorem reaches_iff_of_closure_eq {S ρ σ : Type*} (N : ReactionNetwork S ρ)
    (M : ReactionNetwork S σ) (h : closure N = closure M)
    (x z : S → ℕ) : Reaches N x z ↔ Reaches M x z := by rw [reaches_iff, h, ← reaches_iff]

private theorem closure_le_of_reaches {S ρ σ : Type*} (N : ReactionNetwork S ρ)
    {M : ReactionNetwork S σ}
    (hn : ∀ j i, N.src j i = 0 ∨ N.prod j i = 0)
    (h : ∀ x z, Reaches N x z → Reaches M x z) : closure N ≤ closure M := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  have hj : Reaches N (N.src j) (N.prod j) := .single ⟨j, selfFires _⟩
  obtain ⟨r, hr, d, h₁, h₂⟩ := (reaches_iff M).mp (h _ _ hj)
  have hd (i : S) : d i = 0 := by
    have ha := congrFun h₁ i
    have hb := congrFun h₂ i
    change N.src j i = r.input i + d i at ha
    change N.prod j i = r.output i + d i at hb
    rcases hn j i with h | h <;> omega
  have eq : pair N j = r := by
    apply ReactionPair.ext <;> funext i
    · simpa [pair, hd] using congrFun h₁ i
    · simpa [pair, hd] using congrFun h₂ i
  exact eq ▸ hr

/-- For two networks with no species present on both sides of any individual reaction,
the closures coincide iff reachability agrees for every ordered pair of states.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Theorem 3.5. -/
theorem closure_eq_iff_of_no_catalysts {S ρ σ : Type*} (N : ReactionNetwork S ρ)
    (M : ReactionNetwork S σ)
    (hn : ∀ j i, N.src j i = 0 ∨ N.prod j i = 0)
    (hm : ∀ j i, M.src j i = 0 ∨ M.prod j i = 0) :
    closure N = closure M ↔ ∀ x z, Reaches N x z ↔ Reaches M x z :=
  ⟨reaches_iff_of_closure_eq N M, fun h => le_antisymm
    (closure_le_of_reaches N hn fun x z => (h x z).mp)
    (closure_le_of_reaches M hm fun x z => (h x z).mpr)⟩

/-- A network is essential if reversing any pair in the reaction closure stays in the closure.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Definition 2.9(iii). -/
def Essential {S ρ : Type*} (N : ReactionNetwork S ρ)
    : Prop := ∀ r ∈ closure N, r.reverse ∈ closure N

/-- Essentiality is equivalent to symmetry of reachability on all states, including the boundary.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Proposition 3.6. -/
theorem essential_iff {S ρ : Type*} (N : ReactionNetwork S ρ)
    : Essential N ↔ ∀ x z, Reaches N x z → Reaches N z x := by
  constructor
  · intro h x z hx
    obtain ⟨r, hr, d, h₁, h₂⟩ := (reaches_iff N).mp hx
    exact (reaches_iff N).mpr ⟨r.reverse, h r hr, d, h₂, h₁⟩
  · intro h r hr
    have hf := h _ _ ((reaches_iff N).mpr ⟨r, hr, selfFires r⟩)
    obtain ⟨s, hs, d, h₁, h₂⟩ := (reaches_iff N).mp hf
    -- The return composite need not itself be the exact reverse: it may use a surplus.
    have eq : s * r * s = r.reverse := by
      apply ReactionPair.ext <;> funext i <;>
        have ha := congrFun h₁ i <;> have hb := congrFun h₂ i <;>
        change r.output i = s.input i + d i at ha <;> change r.input i = s.output i + d i at hb
      · change s.input i + (r.input i - s.output i) +
          (s.input i - (r.output i + (s.output i - r.input i))) = r.output i
        omega
      · change s.output i + ((r.output i + (s.output i - r.input i)) - s.input i) = r.input i
        omega
    exact eq ▸ (closure N).mul_mem ((closure N).mul_mem hs hr) hs

/-- A weakly reversible network is essential: paths of matching complexes can be fired with
any fixed surplus, so they can return from each active reaction step.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Definition 2.9 and Lemma 2.10. -/
theorem essential_of_weaklyReversible {S ρ : Type*} (N : ReactionNetwork S ρ)
    (h : N.IsWeaklyReversible) : Essential N := by
  apply (essential_iff N).mpr
  intro x z hx
  induction hx with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨j, d, rfl, rfl⟩ := hs
    have liftPath {a b : S → ℕ} (hp : Relation.ReflTransGen N.Reacts a b) :
        Reaches N (a + d) (b + d) := by
      induction hp with
      | refl => exact .refl
      | tail _ he hi =>
        obtain ⟨k, rfl, rfl⟩ := he
        exact hi.tail ⟨k, d, rfl, rfl⟩
    exact (liftPath (h j)).trans ih

end Network

end ReactionNetworkAlgebra

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.DeriveFintype

/-!
# An infinite finitely generated 2-group on binary words

A directed generator reads a cyclic five-bit string of even parity. At a leading `true` it
rotates the string and descends. At `false` it flips the next bit if the string starts with
one. The initial run of ones controls the cost of the two induced actions on suffixes.
-/

namespace MathlibExt.GroupTheory.EngelSeed

open Equiv

-- The omitted fifth bit is the xor of the other four.
private abbrev State := Bool × Bool × Bool × Bool

private def rotate (x : State) : State :=
  (x.2.1, x.2.2.1, x.2.2.2, x.1 ^^ x.2.1 ^^ x.2.2.1 ^^ x.2.2.2)

private def combine (x y : State) : State :=
  (x.1 ^^ y.1, x.2.1 ^^ y.2.1, x.2.2.1 ^^ y.2.2.1, x.2.2.2 ^^ y.2.2.2)

private def run (x : State) : ℕ :=
  if x.1 then if x.2.1 then if x.2.2.1 then if x.2.2.2 then 4 else 3 else 2 else 1 else 0

private def switch : List Bool → List Bool
  | [] => []
  | z :: zs => (!z) :: zs

private def directed (x : State) : List Bool → List Bool
  | [] => []
  | false :: zs => false :: (if x.1 then switch zs else zs)
  | true :: zs => true :: directed (rotate x) zs

private theorem directed_mul (x y : State) (zs : List Bool) :
    directed x (directed y zs) = directed (combine x y) zs := by
  have rot : ∀ x y : State, combine (rotate x) (rotate y) = rotate (combine x y) := by
    decide +kernel
  induction zs generalizing x y with
  | nil => rfl
  | cons z zs ih =>
    cases z with
    | false =>
      obtain ⟨a, x⟩ := x
      obtain ⟨b, y⟩ := y
      cases a <;> cases b <;> cases zs <;> simp [directed, combine, switch]
    | true => simp only [directed, ih, rot]

private inductive Letter where
  | root
  | vec (x : State)
  deriving Fintype

open Letter

private def act : Letter → List Bool → List Bool
  | root => switch
  | vec x => directed x

private theorem involutive (a : Letter) : Function.Involutive (act a) := by
  intro zs
  cases a with
  | root => cases zs <;> simp [act, switch]
  | vec x =>
    have h : ∀ x : State, combine x x = (false, false, false, false) := by decide +kernel
    rw [act, directed_mul, h]
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      cases z
      · rfl
      · exact congrArg (true :: ·) ih

private def gen (a : Letter) := (involutive a).toPerm (act a)

private def eval (w : List Letter) : Perm (List Bool) := (w.map gen).prod

private theorem eval_append (w u : List Letter) : eval (w ++ u) = eval w * eval u := by
  simp [eval]

private def cost : Letter → ℕ
  | root => 5
  | vec x => 5 + run x

private def weight (w : List Letter) := (w.map cost).sum

private theorem weight_append (w u : List Letter) : weight (w ++ u) = weight w + weight u := by
  simp [weight]

private theorem weight_cons (a : Letter) (w : List Letter) :
    weight (a :: w) = cost a + weight w := by
  simp [weight]

private def bit : List Letter → Bool → Bool
  | [], z => z
  | root :: w, z => !(bit w z)
  | vec _ :: w, z => bit w z

private def child : Letter → Bool → List Letter
  | root, _ => []
  | vec x, false => if x.1 then [root] else []
  | vec x, true => [vec (rotate x)]

private def below : List Letter → Bool → List Letter
  | [], _ => []
  | a :: w, z => child a (bit w z) ++ below w z

private theorem eval_cons_bit (w : List Letter) (z : Bool) (zs : List Bool) :
    eval w (z :: zs) = bit w z :: eval (below w z) zs := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [show eval (a :: w) = gen a * eval w by rfl, Perm.mul_apply, ih, below, eval_append,
      Perm.mul_apply]
    cases a with
    | root => rfl
    | vec x =>
      rw [bit]
      cases bit w z with
      | true => rfl
      | false =>
        change directed x (false :: _) = _
        rw [directed, child]
        split <;> rfl

private theorem bit_true (w : List Letter) : bit w true = !(bit w false) := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [bit, ih]

private theorem bit_append (w u : List Letter) (z : Bool) :
    bit (w ++ u) z = bit w (bit u z) := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [bit, ih]

private theorem below_append (w u : List Letter) (z : Bool) :
    below (w ++ u) z = below w (bit u z) ++ below u z := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [below, bit_append, ih]

private def total (w : List Letter) := weight (below w false) + weight (below w true)

private theorem total_cons (a : Letter) (w : List Letter) :
    total (a :: w) = weight (child a false) + weight (child a true) + total w := by
  simp only [total, below, weight_append, bit_true w]
  cases bit w false <;> simp <;> omega

-- A leading one spends five on the left but shortens the run on the right. A leading
-- zero spends nothing on the left, and even parity bounds the new run by four.
private theorem total_vec (x : State) (w : List Letter) :
    total (vec x :: w) < cost (vec x) + 5 + total w := by
  rw [total_cons]
  have price : ∀ v : State,
      weight (child (vec v) false) + weight (child (vec v) true) < cost (vec v) + 5 := by
    decide +kernel
  exact Nat.add_lt_add_right (price x) _

private theorem merge_vec (x y : State) (w : List Letter) :
    ∃ u, eval u = eval (vec x :: vec y :: w) ∧ weight u < weight (vec x :: vec y :: w) := by
  have e : gen (vec (combine x y)) = gen (vec x) * gen (vec y) :=
    Perm.ext fun zs => (directed_mul x y zs).symm
  refine ⟨vec (combine x y) :: w, by simp [eval, e, mul_assoc], ?_⟩
  have small : ∀ v : State, run v ≤ 4 := by decide +kernel
  have := small (combine x y)
  simp only [weight_cons, cost]
  omega

private def Minimal (w : List Letter) := ∀ u, eval u = eval w → weight w ≤ weight u

private theorem minimal_tail {a : Letter} {w : List Letter} (h : Minimal (a :: w)) : Minimal w := by
  intro u hu
  have e : eval (a :: u) = eval (a :: w) := congrArg (gen a * ·) hu
  simpa only [weight_cons, add_le_add_iff_left] using h _ e

-- Only the first vector can lack a preceding flip. Adjacent vectors would contradict
-- minimality, since their product costs at most nine and the pair costs at least ten.
private theorem total_bound (w : List Letter) (h : Minimal w) : total w < weight w + 5 := by
  match w with
  | [] => decide
  | root :: u =>
    have ih := total_bound u (minimal_tail h)
    change total u < 5 + weight u + 5
    omega
  | [vec x] => exact total_vec x []
  | vec x :: root :: u =>
    have ih := total_bound u (minimal_tail (minimal_tail h))
    have hx := total_vec x (root :: u)
    change total _ < cost (vec x) + 5 + total u at hx
    change total _ < cost (vec x) + (5 + weight u) + 5
    omega
  | vec x :: vec y :: u =>
    obtain ⟨v, hv, lt⟩ := merge_vec x y u
    exact (lt.not_ge (h v hv)).elim

-- If the permutation swaps the branches, each section of its square uses both original
-- sections exactly once. This is why we bound the sum rather than each weight separately.
private theorem descend (w : List Letter) (h : total w < weight w) :
    ∃ u, (u = w ∨ u = w ++ w) ∧ ∀ z, bit u z = z ∧ weight (below u z) < weight w := by
  unfold total at h
  have hb := bit_true w
  cases he : bit w false with
  | false =>
    refine ⟨w, Or.inl rfl, fun z => ?_⟩
    cases z <;> simp [he, hb] <;> omega
  | true =>
    refine ⟨w ++ w, Or.inr rfl, fun z => ?_⟩
    cases z <;> simp [bit_append, below_append, weight_append, he, hb] <;> omega

private def Killed (g : Perm (List Bool)) := ∃ k : ℕ, g ^ (2 ^ k : ℕ) = 1

private theorem killed_of_sections (u : List Letter) (h : ∀ z, bit u z = z)
    (hk : ∀ z, Killed (eval (below u z))) : Killed (eval u) := by
  choose k hk using hk
  let n := max (k false) (k true)
  have vanish (z : Bool) : eval (below u z) ^ (2 ^ n : ℕ) = 1 := by
    have le : k z ≤ n := by cases z <;> simp [n]
    rw [← Nat.add_sub_of_le le, pow_add, pow_mul, hk, one_pow]
  have fix (v : List Letter) : eval v [] = [] := by
    induction v with
    | nil => rfl
    | cons a w ih =>
      rw [show eval (a :: w) = gen a * eval w by rfl, Perm.mul_apply, ih]
      cases a <;> rfl
  refine ⟨n, Perm.ext fun zs => ?_⟩
  cases zs with
  | nil =>
    suffices ∀ m : ℕ, (eval u ^ m) [] = [] from this _
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Perm.mul_apply, ih, fix]
  | cons z zs =>
    have step (m : ℕ) : (eval u ^ m) (z :: zs) = z :: (eval (below u z) ^ m) zs := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply, ih, eval_cons_bit, h, pow_succ', Perm.mul_apply]
    rw [step, vanish]
    rfl

private theorem killed_root (w : List Letter)
    (ih : ∀ u, weight u < weight (root :: w) → Killed (eval u)) : Killed (eval (root :: w)) := by
  by_cases hm : Minimal (root :: w)
  · have ht := total_bound w (minimal_tail hm)
    have lt : total (root :: w) < weight (root :: w) := by
      change total w < 5 + weight w
      omega
    obtain ⟨u, hu, hs⟩ := descend _ lt
    obtain ⟨k, hk⟩ := killed_of_sections u (fun z => (hs z).1) (fun z => ih _ (hs z).2)
    rcases hu with rfl | rfl
    · exact ⟨k, hk⟩
    · rw [eval_append, ← sq] at hk
      exact ⟨k + 1, by rw [pow_succ', pow_mul, hk]⟩
  · unfold Minimal at hm
    push Not at hm
    obtain ⟨u, hu, lt⟩ := hm
    rw [← hu]
    exact ih u lt

private theorem killed (w : List Letter) : Killed (eval w) := by
  induction w using (measure weight).wf.induction with
  | h w ih =>
    change ∀ u, weight u < weight w → Killed (eval u) at ih
    match w with
    | [] => exact ⟨0, by simp [eval]⟩
    | root :: u => exact killed_root u ih
    | [vec x] =>
      refine ⟨1, ?_⟩
      rw [pow_one, sq]
      simp only [eval, List.map_singleton, List.prod_singleton]
      exact Perm.ext (involutive (vec x))
    | vec x :: root :: u =>
      -- Move the first letter to the end. Conjugating does not change the exponent.
      have eq : weight (root :: (u ++ [vec x])) = weight (vec x :: root :: u) := by
        simp only [weight_cons, weight_append, show weight [] = 0 by rfl]
        omega
      obtain ⟨k, hk⟩ := killed_root (u ++ [vec x]) (by rw [eq]; exact ih)
      have comm : SemiconjBy (gen (vec x)) (eval (root :: (u ++ [vec x])))
          (eval (vec x :: root :: u)) := by simp [SemiconjBy, eval, mul_assoc]
      refine ⟨k, mul_right_cancel (b := gen (vec x)) ?_⟩
      rw [← (comm.pow_right _).eq, hk, mul_one, one_mul]
    | vec x :: vec y :: u =>
      obtain ⟨v, hv, lt⟩ := merge_vec x y u
      rw [← hv]
      exact ih v lt

private def seed := Subgroup.closure (Set.range gen)

private theorem spelling {g : Perm (List Bool)} (hg : g ∈ seed) : ∃ w, eval w = g := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨[], rfl⟩
  | mul_left _ hx _ _ ih =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := ih
    exact ⟨a :: w, rfl⟩
  | inv_mul_cancel _ hx _ _ ih =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := ih
    exact ⟨a :: w, rfl⟩

private def generator (a : Letter) : seed := ⟨gen a, Subgroup.subset_closure ⟨a, rfl⟩⟩

private theorem lift_letter (a : Letter) : ∃ f : seed, ∀ zs : List Bool,
    f.val (true :: zs) = true :: gen a zs := by
  cases a with
  | root =>
    exact ⟨generator root * generator (vec (true, true, false, false)) * generator root,
      fun _ => rfl⟩
  | vec x =>
    have cycle : ∀ v : State, rotate (rotate (rotate (rotate (rotate v)))) = v := by
      decide +kernel
    refine ⟨generator (vec (rotate (rotate (rotate (rotate x))))), fun zs => ?_⟩
    change true :: directed (rotate (rotate (rotate (rotate (rotate x))))) zs = _
    rw [cycle]
    rfl

-- Choosing a lift for each permutation gives a self-injection missing the root flip.
private theorem infinite_seed : Infinite seed := by
  have lift (g : seed) : ∃ f : seed, ∀ zs : List Bool, f.val (true :: zs) = true :: g.val zs := by
    obtain ⟨w, hw⟩ := spelling g.property
    rw [← hw]
    clear hw
    induction w with
    | nil => exact ⟨1, fun _ => rfl⟩
    | cons a w ih =>
      obtain ⟨f, hf⟩ := lift_letter a
      obtain ⟨d, hd⟩ := ih
      refine ⟨f * d, fun zs => ?_⟩
      rw [Subgroup.coe_mul, Perm.mul_apply, hd, hf]
      rfl
  choose f hf using lift
  have inj : Function.Injective f := by
    intro g d e
    apply Subtype.ext
    apply Perm.ext
    intro zs
    have eq := hf g zs
    rw [e, hf] at eq
    exact (List.cons.inj eq).2.symm
  constructor
  intro h
  obtain ⟨g, hg⟩ := Finite.surjective_of_injective inj (generator root)
  have eq := hf g []
  rw [hg] at eq
  exact Bool.false_ne_true (List.cons.inj eq).1

/-- There is an infinite finitely generated 2-group in `Type` with two noncommuting elements,
the first of which squares to the identity. -/
public theorem exists_twoGroup :
    ∃ (H : Type) (_ : Group H), Infinite H ∧ Group.FG H ∧ IsPGroup 2 H ∧
      ∃ a b : H, a * a = 1 ∧ a * b ≠ b * a := by
  refine ⟨seed, inferInstance, infinite_seed, ?_, ?_, generator root,
    generator (vec (true, true, false, false)), ?_, ?_⟩
  · exact (Group.fg_iff_subgroup_fg seed).mpr
      ((Subgroup.fg_iff seed).mpr ⟨Set.range gen, rfl, Set.finite_range _⟩)
  · intro g
    obtain ⟨w, hw⟩ := spelling g.property
    obtain ⟨k, hk⟩ := killed w
    rw [hw] at hk
    exact ⟨k, Subtype.ext hk⟩
  · exact Subtype.ext (Perm.ext (involutive root))
  · intro e
    have h := congrArg (fun g : seed => g.val [false, false]) e
    change [true, true] = [true, false] at h
    contradiction

end MathlibExt.GroupTheory.EngelSeed

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Bounded distinguishing assignments for DNF minimality

The universal challenger writes a strictly shorter DNF. The reply need not give a truth table
for all possible identifiers: one bit per *occurrence* across the two formulas suffices, even
when the challenger introduces fresh variable names. Looking up the first matching occurrence
always gives a consistent assignment.
-/

@[expose] public section

namespace Cslib.Complexity.DNFMinimality
open MetaMathlibExt.BitstringEncoding
private abbrev Name := List Bool
private abbrev Lit := Name × Bool
private abbrev Tok := Option Lit

/-- **DNF syntax with binary variable names.**
A formula is a list of disjuncts, each a list of signed literals. Variable identifiers are
finite bitstrings with literal equality, so leading zeroes are significant. The empty formula
represents false; an empty term represents true. Repetitions and contradictory terms are legal.

Source: Arora and Barak, 8 January 2007 web draft, §5.1, MIN-DNF display, p. 92,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text quantifies over smaller formulas and distinguishing assignments. The binary
variable-name syntax is defined here. -/
abbrev Formula := List (List (List Bool × Bool))

/-- **DNF evaluation by a single valuation.**
A signed literal holds if the valuation returns its polarity. A term holds if every literal
holds and the formula holds if some term holds. The same valuation supplies every occurrence,
including occurrences of a name shared by two formulas being compared.

Source: Arora and Barak, 8 January 2007 web draft, §5.1, MIN-DNF display, p. 92,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text quantifies over smaller formulas and distinguishing assignments. The valuation
convention for these named formulas is defined here. -/
def eval (f : Formula) (v : List Bool → Bool) := f.any fun t => t.all fun l => v l.1 == l.2
private def token : Tok → List Bool
  | none => [false]
  | some (n,p) => true :: p :: delimit n
private def terms (f : Formula) : List Tok := f.flatMap fun t => t.map some ++ [none]

/-- **Self-delimiting binary formula description.**
A zero ends a term. A one introduces a polarity bit followed by a framed variable name, with a
one before each payload bit and a terminating zero. The name can be empty. Description length
in bits is the size used for strict comparison; no promise of a common ambient variable list is
made for competing formulas.

Source: encoding defined here for Arora–Barak, joint 8 January 2007 draft, §5.1, p. 92,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text compares formula sizes but
does not fix this binary serialization. -/
@[no_expose] def encode (f : Formula) := (terms f).flatMap token
private def pop : List Bool → Option (Tok × List Bool)
  | false::s => some (none,s)
  | true::b::s => (undelimit s).map fun (name,r) => (some (name,b),r)
  | _ => none
private theorem pop_token (t : Tok) (s : List Bool) : pop (token t ++ s) = some (t,s) := by
  rcases t with _ | ⟨n,p⟩ <;> simp [token,pop]
private def lex : ℕ → List Bool → Option (List Tok)
  | _,[] => some []
  | 0,_::_ => none
  | k+1,b::s => (pop (b::s)).bind (fun (a,r) => (lex k r).map (a :: ·))
private theorem lex_tokens (ts : List Tok) (fuel : ℕ) (h : ts.length ≤ fuel) :
    lex fuel (ts.flatMap token) = some ts := by
  induction ts generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons t ts ih => cases fuel with
    | zero => simp at h
    | succ k =>
      have step : ∀ l : List Bool, l ≠ [] → lex (k+1) l = (pop l).bind
          (fun (a,r) => (lex k r).map (a :: ·)) := by rintro (_ | ⟨b,s⟩) ne <;> simp_all [lex]
      rw [List.flatMap_cons,step, pop_token]
      · simp [ih k (by simpa using h)]
      · cases t <;> simp [token]
private def collect : List Tok → List Lit → Option Formula
  | [],cur => if cur.isEmpty then some [] else none
  | none::ts,cur => (collect ts []).map (cur.reverse :: ·)
  | some l::ts,cur => collect ts (l::cur)
private theorem collect_term (t cur : List Lit) (ts : List Tok) :
    collect (t.map some ++ none::ts) cur = (collect ts []).map ((cur.reverse ++ t) :: ·) := by
  induction t generalizing cur with
  | nil => simp [collect]
  | cons l t ih => simp [collect,ih,List.append_assoc]
private theorem collect_terms (f : Formula) : collect (terms f) [] = some f := by
  induction f with
  | nil => rfl
  | cons t f ih => change collect ((t.map some ++ [none]) ++ terms f) [] = _
                   rw [List.append_assoc]; simp [collect_term,ih]
private def parse (s : List Bool) : Option Formula := (lex s.length s).bind (collect · [])
private theorem parse_encode (f : Formula) : parse (encode f) = some f := by
  have lb (ts : List Tok) : ts.length ≤ (ts.flatMap token).length := by
    induction ts with
    | nil => rfl
    | cons t ts ih => cases t <;> simp [token,List.flatMap_cons] at * <;> omega
  unfold parse encode; rw [lex_tokens _ _ (lb _)]; exact collect_terms f

private def vars (f : Formula) : List Name := f.flatMap (List.map Prod.fst)
private def weight (t : List Lit) := (t.map fun l => l.1.length+1).sum
private def volume (f : Formula) := (f.map weight).sum
private theorem vol_le (f : Formula) :
    (vars f).length ≤ volume f ∧ volume f ≤ (encode f).length := by
  have term (t : List Lit) :
      t.length ≤ weight t ∧ weight t ≤ ((t.map some).flatMap token).length := by
    induction t with
    | nil => simp [weight]
    | cons l t ih =>
      change _ ≤ l.1.length+1+weight t ∧
        l.1.length+1+weight t ≤ ((token (some l)) ++ (t.map some).flatMap token).length
      rw [List.length_cons,List.length_append]
      simp only [token,List.length_cons,length_delimit]; omega
  induction f with
  | nil => simp [vars,volume,encode,terms]
  | cons t f ih =>
    have h := term t; change (t.map Prod.fst ++ vars f).length ≤ weight t+volume f ∧ _
    have en : encode (t::f) = (t.map some).flatMap token ++ [false] ++ encode f := by
      simp [encode,terms,List.flatMap_append,token,List.append_assoc]
    rw [en]; change _ ∧ weight t+volume f ≤ _; simp only [List.length_append,List.length_map]; omega

private def sameName : Name → Name → Bool × ℕ
  | [],ys => (ys.isEmpty,1)
  | _::_,[] => (false,1)
  | x::xs,y::ys => if x = y then let r := sameName xs ys; (r.1,r.2+1) else (false,1)
private theorem same_ok (x y : Name) :
    (sameName x y).1 = (x == y) ∧ (sameName x y).2 ≤ x.length+1 := by
  induction x generalizing y with
  | nil => cases y <;> exact ⟨rfl,le_rfl⟩
  | cons a x ih => cases y with
    | nil => simp [sameName]
    | cons b y => by_cases e : a = b <;> simp_all [sameName,List.cons_beq_cons]
private def lookup (name : Name) : List (Name × Bool) → Bool × ℕ
  | [] => (false,0)
  | (n,b)::rest => let t := sameName name n
                    if t.1 then (b,t.2) else let r := lookup name rest; (r.1,t.2+r.2)
private theorem lookup_cost (name : Name) (t : List (Name × Bool)) :
    (lookup name t).2 ≤ t.length*(name.length+1) := by
  induction t with
  | nil => simp [lookup]
  | cons p t ih =>
    obtain ⟨n,b⟩ := p; have := (same_ok name n).2
    simp only [lookup,List.length_cons,Nat.succ_mul]; split_ifs <;> omega
private theorem lookup_yes (names : List Name) (v : Name → Bool) (x : Name) (mem : x ∈ names) :
    (lookup x (names.zip (names.map v))).1 = v x := by
  induction names with
  | nil => simp at mem
  | cons n l ih =>
    simp only [List.map_cons,List.zip_cons_cons,lookup,(same_ok x n).1,beq_iff_eq]; split_ifs with h
    · rw [h]
    · exact ih ((List.mem_cons.mp mem).resolve_left h)
private def termRun (tab : List (Name × Bool)) : List Lit → Bool × ℕ
  | [] => (true,0)
  | l::t => let q := lookup l.1 tab; let r := termRun tab t; ((q.1 == l.2) && r.1,q.2+r.2)
private def formRun (tab : List (Name × Bool)) : Formula → Bool × ℕ
  | [] => (false,0)
  | t::f => let q := termRun tab t; let r := formRun tab f; (q.1 || r.1,q.2+r.2)
private theorem run_spec (tab : List (Name × Bool)) (f : Formula) :
    (formRun tab f).1 = eval f (fun x => (lookup x tab).1) ∧
      (formRun tab f).2 ≤ tab.length*volume f := by
  have term (t : List Lit) : (termRun tab t).1 = t.all (fun l => (lookup l.1 tab).1 == l.2) ∧
      (termRun tab t).2 ≤ tab.length*weight t := by
    induction t with
    | nil => simp [termRun,weight]
    | cons l t ih =>
      have cost := lookup_cost l.1 tab
      simp only [termRun,List.all_cons,ih.1,true_and]
      change _ ≤ tab.length*(l.1.length+1+weight t); rw [Nat.mul_add]; omega
  induction f with
  | nil => simp [formRun,volume,eval]
  | cons t f ih =>
    obtain ⟨ok,le⟩ := term t; refine ⟨by simp [formRun,ok,eval,ih.1],?_⟩
    change (termRun tab t).2+(formRun tab f).2 ≤ tab.length*(weight t+volume f)
    rw [Nat.mul_add]; omega
private theorem ext_eval {v z : Name → Bool} (f : Formula) (e : ∀ x ∈ vars f, v x = z x) :
    eval f v = eval f z := by
  apply Bool.eq_iff_iff.mpr
  simp only [eval,List.any_eq_true,List.all_eq_true,beq_iff_eq]
  apply exists_congr; intro t; apply and_congr_right; intro ht
  apply forall_congr'; intro p; apply forall_congr'; intro hp
  rw [e p.1 (List.mem_flatMap.mpr ⟨t,ht,List.mem_map_of_mem hp⟩)]

/-- **Reply to a proposed smaller DNF.**
Given the original formula, a binary candidate and a reply word, ignore any candidate that is
not a canonical shorter formula. Otherwise read reply bits against the variable occurrences in
both formulas, using the first bit associated with each identifier. Accept exactly if the two
formulas disagree. The counter reports inspected name bits and terminators in assignment lookup,
not parsing, length tests or the cost of list administration.

Source: Arora–Barak, joint 8 January 2007 web draft, §5.1, MIN-DNF display, p. 92,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This total binary verifier and its
lookup counter are defined here for the universal-candidate, existential-assignment test. -/
@[no_expose] def challenge (f : Formula) (candidate reply : List Bool) : Bool × ℕ :=
  if candidate.length < (encode f).length then match parse candidate with
    | none => (true,0)
    | some g => if encode g = candidate then
                  let tab := (vars f ++ vars g).zip reply
                  let a := formRun tab f; let b := formRun tab g; (a.1 != b.1,a.2+b.2)
                else (true,0)
  else (true,0)

/-- **Minimality is a bounded universal-existential game.**
An encoded DNF of length $m$ has minimum description length among all DNFs computing its
Boolean function if and only if every candidate word of length at most $m$ has an accepting
reply of length at most $2m$. Assignments range over every possible binary name, not just names
in the original. Only valid strictly shorter challengers impose an obligation.

Source: Arora–Barak, 8 January 2007 joint web draft, §5.1, displayed characterization of
MIN-DNF, p. 92, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source asks for a
distinguishing assignment. The bounds and fresh-name-safe word representation are proved here. -/
theorem minimal_iff (f : Formula) :
    (∀ g : Formula, (∀ v, eval g v = eval f v) → (encode f).length ≤ (encode g).length) ↔
      ∀ c : List Bool, c.length ≤ (encode f).length → ∃ r : List Bool,
        r.length ≤ 2*(encode f).length ∧ (challenge f c r).1 = true := by
  classical
  constructor
  · intro best c _; by_cases lt : c.length < (encode f).length
    · cases hg : parse c with
      | none => exact ⟨[],by simp,by simp [challenge,lt,hg]⟩
      | some g =>
        by_cases he : encode g = c
        · subst c; have diff : ¬∀ v, eval g v = eval f v := fun e => lt.not_ge (best g e)
          push Not at diff; obtain ⟨v,h⟩ := diff
          let ns := vars f ++ vars g
          let r := ns.map v
          have le₁ := vol_le f; have le₂ := vol_le g
          refine ⟨r,by dsimp [r,ns]; simp only [List.length_map,List.length_append]; omega,?_⟩
          let tab := ns.zip r
          have agree (x) (mem : x ∈ ns) : (lookup x tab).1 = v x := lookup_yes ns v x mem
          have af := ext_eval f (v := fun x => (lookup x tab).1) (z := v)
            (fun x hx => agree x (List.mem_append_left _ hx))
          have ag := ext_eval g (v := fun x => (lookup x tab).1) (z := v)
            (fun x hx => agree x (List.mem_append_right _ hx))
          simp only [challenge,lt,ite_true,parse_encode]
          change ((formRun tab f).1 != (formRun tab g).1) = true
          simp [(run_spec tab f).1,(run_spec tab g).1,af,ag,Ne.symm h]
        · exact ⟨[],by simp,by simp [challenge,lt,hg,he]⟩
    · exact ⟨[],by simp,by simp [challenge,lt]⟩
  · intro pass g same; by_contra! lt
    obtain ⟨r,_,ok⟩ := pass (encode g) lt.le
    let tab := (vars f ++ vars g).zip r
    have eq := same (fun x => (lookup x tab).1)
    simp only [challenge,lt,ite_true,parse_encode] at ok
    change ((formRun tab f).1 != (formRun tab g).1) = true at ok
    rw [(run_spec tab f).1,(run_spec tab g).1,eq] at ok; simp at ok

/-- **Quadratic lookup cost for one distinguishing assignment.**
For an original encoding of length $m$, the binary verifier inspects at most $4m^2$ identifier
bits or name-end tests during assignment lookup, on every candidate and reply. The bound does
not depend on the numerical magnitude of any variable name or on the number of valuations.

Source: quantitative refinement proved here for Arora–Barak, joint 8 January 2007 web draft,
§5.1, p. 92, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives the
quantified criterion, not this operation count or an exact bit-machine running time. -/
theorem lookup_bound (f : Formula) (c r : List Bool) :
    (challenge f c r).2 ≤ 4*(encode f).length^2 := by
  unfold challenge; split_ifs with lt; swap; · simp
  cases hg : parse c with
  | none => simp
  | some g =>
    dsimp only; split_ifs with e; swap; · simp
    let t := (vars f ++ vars g).zip r
    have lf := vol_le f; have lg := vol_le g
    have size : t.length ≤ 2*(encode f).length := by dsimp [t]; simp; rw [←e] at lt; omega
    have termsLe : volume f+volume g ≤ 2*(encode f).length := by rw [←e] at lt; omega
    have p := Nat.mul_le_mul size termsLe
    rw [Nat.mul_add] at p; change (formRun t f).2+(formRun t g).2 ≤ _
    nlinarith only [(run_spec t f).2,(run_spec t g).2,p]

-- For literal-count size, a short candidate might mention an arbitrarily long fresh name, or
-- have arbitrarily many empty disjuncts. Remove fresh names by assigning them false, and replace
-- any disjunction containing the empty term by a single empty term. Neither operation adds a
-- literal. These two details are necessary to get a bounded universal *binary* challenge.
private def trim (f : Formula) (t : List Lit) : Option (List Lit) :=
  if t.any (fun l => decide (l.1 ∉ vars f) && l.2) then none
  else some (t.filter fun l => decide (l.1 ∈ vars f))
private def restricted (f g : Formula) := g.filterMap (trim f)
private def short (f g : Formula) : Formula :=
  let s := restricted f g
  if s.any List.isEmpty then [[]] else s
private def fix (f : Formula) (v : Name → Bool) (x : Name) := if x ∈ vars f then v x else false
private theorem trim_sat (f : Formula) (v : Name → Bool) (t : List Lit) :
    (∃ a ∈ trim f t, ∀ l ∈ a, v l.1 = l.2) ↔ ∀ l ∈ t, fix f v l.1 = l.2 := by
  unfold trim; split_ifs with bad
  · simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at bad
    obtain ⟨l,hl,out,ht⟩ := bad; simp only [Option.not_mem_none,false_and,exists_false,false_iff]
    intro h; simpa [fix,out,ht] using h l hl
  · simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at bad
    simp only [Option.mem_some_iff,exists_eq_left',List.mem_filter,decide_eq_true_eq]
    constructor
    · intro h l hl; by_cases ok : l.1 ∈ vars f
      · simpa [fix,ok] using h l ⟨hl,ok⟩
      · have neg : l.2 = false := by
          cases e : l.2 <;> first | rfl | exact False.elim (bad ⟨l,hl,ok,e⟩)
        simp [fix,ok,neg]
    · rintro h l ⟨hl,ok⟩; simpa [fix,ok] using h l hl
private theorem short_eval (f g : Formula) (v : Name → Bool) :
    eval (short f g) v = eval g (fix f v) := by
  have eq : eval (restricted f g) v = eval g (fix f v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [eval,List.any_eq_true,List.all_eq_true,beq_iff_eq,restricted,
      List.mem_filterMap]; constructor
    · rintro ⟨r,⟨t,ht,he⟩,ok⟩; exact ⟨t,ht,(trim_sat f v t).mp ⟨r,he,ok⟩⟩
    · rintro ⟨t,ht,h⟩; obtain ⟨r,he,ok⟩ := (trim_sat f v t).mpr h; exact ⟨r,⟨t,ht,he⟩,ok⟩
  rw [←eq]; dsimp only [short]; split_ifs with h
  · have mem : [] ∈ restricted f g := by simpa using h
    have yes : eval (restricted f g) v = true := List.any_eq_true.mpr ⟨[],mem,rfl⟩
    rw [yes]; rfl
  · rfl
private theorem count_cons (t : List Lit) (g : Formula) :
    (vars (t::g)).length = t.length+(vars g).length := by simp [vars]
private theorem restricted_count (f g : Formula) :
    (vars (restricted f g)).length ≤ (vars g).length := by
  induction g with
  | nil => rfl
  | cons t g ih =>
    rw [count_cons]; unfold restricted; simp only [List.filterMap_cons,trim]; split_ifs
    · exact ih.trans (Nat.le_add_left ..)
    · rw [count_cons]; exact Nat.add_le_add (List.length_filter_le ..) ih
private theorem name_le (f : Formula) (x : Name) (hx : x ∈ vars f) :
    x.length ≤ (encode f).length := by
  obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp hx
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp hm
  subst x
  have elem {A} (sz : A → ℕ) {a : A} {ls : List A} (h : a ∈ ls) : sz a ≤ (ls.map sz).sum := by
    induction ls with
    | nil => simp at h
    | cons b bs ih =>
      rcases List.mem_cons.mp h with rfl | h <;> simp only [List.map_cons,List.sum_cons]
      · omega
      · have := ih h; omega
  have lo := elem (fun p : Lit => p.1.length+1) hl
  have hi := elem weight ht; have := (vol_le f).2; change _ ≤ weight t at lo
  change weight t ≤ volume f at hi; omega
private theorem code_bound (g : Formula) (m : ℕ) (ne : [] ∉ g)
    (small : ∀ t ∈ g, ∀ l ∈ t, l.1.length ≤ m) :
    (encode g).length ≤ (vars g).length*(2*m+4) := by
  induction g with
  | nil => simp [encode,terms,vars]
  | cons t g ih =>
    have lo := small t (by simp)
    have hi := ih (fun h => ne (List.mem_cons_of_mem _ h))
      (fun u hu => small u (List.mem_cons_of_mem _ hu))
    have term : ∀ t : List Lit, (∀ l ∈ t, l.1.length ≤ m) →
        ((t.map some).flatMap token).length ≤ t.length*(2*m+3) := by
      intro t; induction t with
      | nil => simp
      | cons l t it => intro h; have bound := h l (by simp)
                       have recBound := it (fun x hx => h x (List.mem_cons_of_mem _ hx))
                       simp only [List.map_cons,List.flatMap_cons,List.length_append,
                         List.length_cons,Nat.succ_mul]
                       simp only [token,List.length_cons,length_delimit]; nlinarith
    have ht := term t lo
    have pos : 0 < t.length := List.length_pos_iff.mpr (fun e => ne (by simp [e]))
    have enc : encode (t::g) = (t.map some).flatMap token ++ [false] ++ encode g := by
      simp [encode,terms,List.flatMap_append,token,List.append_assoc]
    rw [enc,count_cons,Nat.add_mul]; simp only [List.length_append,List.length_cons,List.length_nil]
    nlinarith

/-- **Size counted by literal occurrences.**
Count each occurrence once, regardless of the length of its identifier. Empty conjunctions and
an empty formula have no occurrences. This size is distinct from the binary description length.

Source: Arora and Barak, 8 January 2007 web draft, §5.1, MIN-DNF display, p. 92,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text quantifies over smaller formulas and distinguishing assignments. Literal-occurrence
count is the size convention chosen here. -/
@[no_expose] def literalCount (f : Formula) : ℕ := (vars f).length

/-- **Literal-count minimality has a polynomial-size universal challenge.**
For an input description of $m$ bits, a DNF has no equivalent formula with fewer literal
occurrences exactly when every formula encoded in at most $1+m(2m+4)$ bits and with fewer
literals differs on some Boolean valuation. All binary names, including fresh names, are
allowed before normalization. The bound also covers a tautology represented by an empty term.

Source: size-convention refinement of the displayed MIN-DNF test in Arora–Barak, joint 8 January
2007 draft, §5.1, p. 92, <https://theory.cs.princeton.edu/complexity/book.pdf>. Here size means
literal occurrences, and polynomial challenge length is proved rather than assumed. -/
theorem literal_minimality (f : Formula) :
    (∀ g : Formula, (∀ v, eval g v = eval f v) → literalCount f ≤ literalCount g) ↔
      ∀ g : Formula, (encode g).length ≤ 1+(encode f).length*(2*(encode f).length+4) →
        literalCount g < literalCount f → ∃ v, eval g v ≠ eval f v := by
  unfold literalCount
  classical
  constructor
  · intro best g _ lt; by_contra! no; exact lt.not_ge (best g no)
  · intro test g eq; by_contra! lt
    let r := restricted f g
    have cr := restricted_count f g
    change (vars r).length ≤ (vars g).length at cr
    have count : (vars (short f g)).length ≤ (vars g).length := by
      dsimp only [short]; split_ifs <;> first | exact cr | exact Nat.zero_le _
    have good (v : Name → Bool) : eval (short f g) v = eval f v :=
      (short_eval f g v).trans ((eq _).trans (ext_eval f (fun x hx => by simp [fix,hx])))
    have size : (encode (short f g)).length ≤ 1+(encode f).length*(2*(encode f).length+4) := by
      dsimp only [short]; split_ifs with h
      · change 1 ≤ _; omega
      · have ne : [] ∉ r := fun mem => h (List.any_eq_true.mpr ⟨[],mem,rfl⟩)
        have bounded : ∀ t ∈ r, ∀ l ∈ t, l.1.length ≤ (encode f).length := by
          intro t ht l hl; obtain ⟨u,hu,e⟩ := List.mem_filterMap.mp ht
          unfold trim at e; split_ifs at e; simp only [Option.some.injEq] at e; subst t
          exact name_le f _ (of_decide_eq_true (List.mem_filter.mp hl).2)
        have cap := code_bound r (encode f).length ne bounded
        have sz := vol_le f
        have boundedCount : (vars r).length ≤ (encode f).length := by omega
        exact cap.trans ((Nat.mul_le_mul_right _ boundedCount).trans (by omega))
    obtain ⟨v,no⟩ := test _ size (by omega); exact no (good v)

/-- **Distinguishing-assignment test when size counts literals, not encoding bits.**
Decode the proposed competitor and ignore it if its encoding is noncanonical or its literal
count is not smaller than the original count. Otherwise interpret the reply against the combined
occurrence list, as for binary-length minimality, and test for disagreement on that assignment.
In this variant a valid competitor can have a longer encoded name than any in the input.

Source: Arora and Barak, 8 January 2007 web draft, §5.1, MIN-DNF display, p. 92,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text quantifies over smaller formulas and distinguishing assignments. The verifier for
this literal-count convention is defined here. -/
@[no_expose] def literalChallenge (f : Formula) (c r : List Bool) : Bool := match parse c with
  | none => true
  | some g => if encode g = c ∧ literalCount g < literalCount f then
                let t := (vars f ++ vars g).zip r; (formRun t f).1 != (formRun t g).1
              else true

/-- **Literal minimality with both quantifiers ranging over bounded bitstrings.**
For an $m$-bit input description, unrestricted semantic minimality by literal count is equivalent
to every candidate of at most $1+m(2m+4)$ bits admitting a passing reply of at most $2m$ bits.
This allows any competing DNF before the size bound is imposed, not only formulas whose variable
names come from the original. No threshold on the numerical values of identifiers is needed.

Source: Arora–Barak, 8 January 2007 joint draft, §5.1, displayed MIN-DNF criterion, p. 92,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These two polynomial bounds are proved
for the specified name encoding and size convention, not quoted from the source. -/
theorem literal_game (f : Formula) :
    (∀ g, (∀ v, eval g v = eval f v) → literalCount f ≤ literalCount g) ↔
    ∀ c : List Bool, c.length ≤ 1+(encode f).length*(2*(encode f).length+4) →
      ∃ r : List Bool, r.length ≤ 2*(encode f).length ∧ literalChallenge f c r = true := by
  classical
  rw [literal_minimality]; constructor
  · intro choose c hc; cases hg : parse c with
    | none => exact ⟨[],by simp,by simp [literalChallenge,hg]⟩
    | some g =>
      by_cases small : encode g = c ∧ literalCount g < literalCount f
      · obtain ⟨v,bad⟩ := choose g (small.1 ▸ hc) small.2
        let ns := vars f ++ vars g
        let tab := ns.zip (ns.map v)
        have lf := vol_le f; have less := small.2; unfold literalCount at less
        refine ⟨ns.map v,by simp [ns]; omega,?_⟩
        have hf := ext_eval f (v := fun x => (lookup x tab).1) (z := v)
          (fun x hx => lookup_yes ns v x (List.mem_append_left _ hx))
        have hh := ext_eval g (v := fun x => (lookup x tab).1) (z := v)
          (fun x hx => lookup_yes ns v x (List.mem_append_right _ hx))
        simp only [literalChallenge,hg,ite_eq_left small]
        change ((formRun tab f).1 != (formRun tab g).1) = true
        simp [(run_spec tab f).1,(run_spec tab g).1,hf,hh,Ne.symm bad]
      · exact ⟨[],by simp,by simp [literalChallenge,hg,small]⟩
  · intro pass g h small
    obtain ⟨r,_,ok⟩ := pass (encode g) h
    let tab := (vars f ++ vars g).zip r
    refine ⟨fun x => (lookup x tab).1,?_⟩
    simp only [literalChallenge,parse_encode,small,and_self,ite_true] at ok
    change ((formRun tab f).1 != (formRun tab g).1) = true at ok
    rw [(run_spec tab f).1,(run_spec tab g).1] at ok; simpa [ne_comm] using ok

end Cslib.Complexity.DNFMinimality

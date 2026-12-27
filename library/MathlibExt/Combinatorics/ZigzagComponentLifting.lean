/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMap
import Mathlib.Tactic

/-!
# Connecting clouds in a zig-zag product

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.4, Algorithm 4.45 and Theorem 4.46, pp. 117–120. Vadhan uses spectral expansion to preserve
connectivity through the square and zig-zag operations and proves a deterministic logspace result.
The finite step counts and walk criteria here do not establish that algorithm’s space complexity.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.RotationMap
namespace CloudPaths
variable {V K L : Type*}

/-- **Endpoint of a labeled walk.** Starting at a vertex, follow the departure labels in
order. At each step keep the neighboring vertex, not the return label. The empty list fixes
the start. The rotation map may describe loops or repeated edges.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.4, Algorithm 4.45, pp. 117–118, uses paths in finite regular graphs. This word evaluator is
defined here without finiteness assumptions. -/
def travel (G : RotationMap V K) (v : V) : List K → V
  | [] => v
  | i :: tail => travel G (G.rot (v,i)).1 tail

private lemma append (G : RotationMap V K) (a b : List K) (v : V) :
    travel G v (a ++ b) = travel G (travel G v a) b := by
  induction a generalizing v with
  | nil => rfl
  | cons i tail ih => exact ih _

/-- **A square-graph walk is exactly an even walk.** For a rotation map and vertices $v,w$,
reaching $w$ from $v$ in $m$ steps of the square is equivalent to reaching it in $2m$ steps
of the original graph. Both directions preserve the order of steps; no dummy loop is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.4, Algorithm 4.45, pp. 117–118, squares the current graph. The exact-length word equivalence
for arbitrary rotation maps is proved here. -/
theorem square_words (G : RotationMap V K) (v w : V) (m : ℕ) :
    (∃ a : List (K × K), a.length = m ∧ travel G.square v a = w) ↔
    ∃ b : List K, b.length = 2*m ∧ travel G v b = w := by
  induction m generalizing v with
  | zero => simp [travel]
  | succ m ih =>
    constructor
    · rintro ⟨a,ha,he⟩; cases a with
      | nil => simp at ha
      | cons p a =>
        obtain ⟨i,j⟩ := p
        obtain ⟨b,hb,hv⟩ := (ih (G.square.rot (v,(i,j))).1).mp ⟨a,by simpa using ha,he⟩
        exact ⟨i::j::b,by simp [hb]; omega,hv⟩
    · rintro ⟨b,hb,he⟩; cases b with
      | nil => simp at hb
      | cons i b => cases b with
        | nil => simp at hb; omega
        | cons j b =>
          obtain ⟨a,ha,hv⟩ := (ih (G.square.rot (v,(i,j))).1).mpr
            ⟨b,by simp only [List.length_cons] at hb; omega,he⟩
          exact ⟨(i,j)::a,by simp [ha],hv⟩

/-- **Projection preserves walk length.** For any two rotation maps forming a zig-zag
product, a walk of length $k$ in the product projects to a length-$k$ walk in the outer
graph. Projection forgets the port but not the outer step, including when that step is a loop.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.4, Algorithm 4.45, pp. 117–118, observes that connected lifted endpoints project to connected
endpoints. The exact word-length statement is proved here. -/
theorem project (G : RotationMap V K) (H : RotationMap K L) (v : V) (i : K)
    (word : List (L × L)) : ∃ w : List K, w.length = word.length ∧
      travel G v w = (travel (G.zigzag H) (v,i) word).1 := by
  induction word generalizing v i with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons p tail ih =>
    let a := (H.rot (i,p.1)).1
    let z := G.rot (v,a)
    let b := (H.rot (z.2,p.2)).1
    obtain ⟨w,hw,he⟩ := ih z.1 b
    exact ⟨a::w,by simp [hw],he⟩

private lemma bounce (G : RotationMap V K) (H : RotationMap K L) (v : V) (i : K)
    (a b back : L) : ∃ r : L, travel (G.zigzag H) (v,i) [(a,back),(r,b)] =
      (v,(H.square.rot (i,(a,b))).1) := by
  let k := (H.rot (i,a)).1
  let z := G.rot (v,k)
  exact ⟨(H.rot (z.2,back)).2,by simp [travel,zigzag,square,z,k,H.rot_rot,G.rot_rot]⟩

/-- **Two product steps implement each inner square step in one cloud.** Given a rotation
map on outer vertices and an inner rotation map on its ports (any label type, possibly empty),
every $s$-step inner-square walk between two ports lifts to a $2s$-step product walk
between those ports of the same outer vertex. Intermediate vertices may leave the cloud.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.4, correctness of Algorithm 4.45, p. 118, uses expansion for connectivity of the product. The
local return construction and its step count are proved here. -/
theorem within_cloud (G : RotationMap V K) (H : RotationMap K L) (v : V) (i : K)
    (s : List (L × L)) : ∃ w : List (L × L), w.length = 2*s.length ∧
      travel (G.zigzag H) (v,i) w = (v,travel H.square i s) := by
  induction s generalizing i with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons p t ih =>
    obtain ⟨r,hr⟩ := bounce G H v i p.1 p.2 p.1
    obtain ⟨w,hw,he⟩ := ih (H.square.rot (i,p)).1
    exact ⟨[(p.1,p.1),(r,p.2)]++w,by simp [hw]; omega,by rw [append,hr]; exact he⟩

/-- **Connect any chosen ports over the endpoints of an outer walk.** Suppose the inner label
type is nonempty and every pair of ports is joined by at most $D$ steps of the inner square.
Given an outer walk of length $k$ from $v$, any port $i$ over $v$ and any port $j$ over the end of
that walk, some product walk of at most $(2D+1)k+2D$ steps goes from $(v,i)$ to the end vertex
with port $j$. Only these endpoints and the length bound are asserted: the product walk need not
project to the given outer walk, and may add outer back-and-forth steps. The bound counts graph
edges, not the time to find such a walk.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.4, Algorithm 4.45, pp. 117–118, allows arbitrary representatives in the endpoint clouds of its
spectral construction. The diameter-based lift is proved here. -/
theorem lift [Nonempty L] (G : RotationMap V K) (H : RotationMap K L) (D : ℕ)
    (small : ∀ i j, ∃ s, s.length ≤ D ∧ travel H.square i s = j) (v : V) (i j : K)
    (word : List K) : ∃ w, w.length ≤ (2*D+1)*word.length+2*D ∧
      travel (G.zigzag H) (v,i) w = (travel G v word,j) := by
  have move u a b : ∃ w, w.length ≤ 2*D ∧ travel (G.zigzag H) (u,a) w = (u,b) := by
    obtain ⟨s,hs,e⟩ := small a b
    obtain ⟨w,hw,ew⟩ := within_cloud G H u a s
    exact ⟨w,by omega,by rwa [e] at ew⟩
  induction word generalizing i v with
  | nil => simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add,travel] using move v i j
  | cons port tail ih =>
    let l := Classical.choice ‹Nonempty L›
    let near := (H.rot (port,l)).1
    let back := (H.rot (port,l)).2
    obtain ⟨pre,hp,ep⟩ := move v i near
    let z := G.rot (v,port)
    let start := (H.rot (z.2,l)).1
    obtain ⟨post,hq,eqp⟩ := ih z.1 start
    have hop : travel (G.zigzag H) (v,near) [(back,l)] = (z.1,start) := by
      simp [travel,zigzag,near,back,H.rot_rot,z,start]
    refine ⟨pre ++ [(back,l)] ++ post, ?_, ?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil,Nat.mul_succ]; omega
    · rw [append,append,ep,hop]; exact eqp

/-- **Squaring and zig-zagging preserve a nonbipartite component.** Let $v$ support an odd
closed walk in the outer rotation graph. Assume that every pair of ports of its square can
be joined by at most $D$ steps of the inner square, and the inner labels are nonempty. For
any $w$ and any chosen ports over $v,w$, the product of the outer square with the inner graph
connects these representatives exactly when the original graph connects $v$ to $w$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.4, Algorithm 4.45 and Theorem 4.46, pp. 117–120. The book proves logspace connectivity; the
component equivalence under walk hypotheses is proved here. -/
theorem component [Nonempty L] (G : RotationMap V K) (H : RotationMap (K × K) L) (D : ℕ)
    (small : ∀ i j, ∃ s, s.length ≤ D ∧ travel H.square i s = j)
    (v w : V) (a b : K × K) (oddLoop : ∃ c, c.length % 2 = 1 ∧ travel G v c = v) :
    (∃ z, travel (G.square.zigzag H) (v,a) z = (w,b)) ↔ ∃ l, travel G v l = w := by
  constructor
  · rintro ⟨z,ez⟩; obtain ⟨s,hs,e⟩ := project G.square H v a z
    rw [ez] at e
    obtain ⟨l,_,el⟩ := (square_words G v w s.length).mp ⟨s,rfl,e⟩; exact ⟨l,el⟩
  · rintro ⟨l,el⟩; obtain ⟨c,hc,ec⟩ := oddLoop
    have even : ∃ k u, u.length = 2*k ∧ travel G v u = w := by
      by_cases h : l.length % 2 = 0
      · exact ⟨l.length/2,l,by omega,el⟩
      · refine ⟨(c.length+l.length)/2,c++l,?_,?_⟩
        · rw [List.length_append]; omega
        · rw [append,ec,el]
    obtain ⟨k,u,hu,eu⟩ := even
    obtain ⟨s,_,es⟩ := (square_words G v w k).mpr ⟨u,hu,eu⟩
    obtain ⟨z,_,ez⟩ := lift G.square H D small v a b s
    exact ⟨z,by rwa [es] at ez⟩

end CloudPaths
end MathlibExt.Combinatorics.RotationMap

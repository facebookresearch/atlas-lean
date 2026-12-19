# Recognizing the radical of a quadratic map

Let $Q:M\to P$ be a quadratic map of modules over a commutative ring. Its radical is the submodule of vectors $v$ with $Q(v)=0$ and $Q(v+w)-Q(v)-Q(w)=0$ for every $w\in M$. A vector $v$ lies in this radical if and only if $Q(v)=0$ and $Q(v+w)=Q(w)$ for every $w\in M$.

Source: Mathlib, [`QuadraticMap.mem_radical_iff'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/QuadraticForm/Radical.lean#L48 "QuadraticMap.mem_radical_iff'").

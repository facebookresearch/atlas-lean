# Value of a concatenation of digit lists

Let $b\in\mathbb N$. For a finite list $L=(d_0,\dots,d_{m-1})$ of natural numbers put

$$
v_b(L)=\sum_{i=0}^{m-1}d_i\,b^i,
$$

so that the first entry is the least significant one. The empty list has value $0$, and $0^0=1$. The
entries need not be smaller than $b$. If $L$ has length $m$ and $L'$ is a second such list, then the
list $LL'$, which is $L$ followed by $L'$, satisfies

$$
v_b(LL')=v_b(L)+b^m\,v_b(L').
$$

Source: Mathlib, [`Nat.ofDigits_append`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Digits/Defs.lean#L166 "Nat.ofDigits_append").

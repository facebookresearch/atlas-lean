# Rank of the symmetric group on $k$-subsets

Let $X$ be a finite set of size $n$ with decidable equality, and let $k$ be an integer with $0 \le k \le n$. The symmetric group of $X$ acts on ordered pairs $(A,B)$ of $k$-element subsets by applying the same permutation to both entries. Pairs with $A=B$ are included.

Two pairs lie in the same orbit if and only if they have the same value of $|A\setminus B|$. For each fixed $A$, the possible values as $B$ varies are exactly the integers from $0$ to $\min(k,n-k)$ inclusive.

The rank of the action on $k$-subsets, meaning the number of these orbits on ordered pairs, is $\min(k,n-k)+1$. For $k=0$ or $k=n$, including $n=0$, the rank is one.

## Sources

- Dixon and Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer, 1996, ISBN 978-0-387-94599-6.

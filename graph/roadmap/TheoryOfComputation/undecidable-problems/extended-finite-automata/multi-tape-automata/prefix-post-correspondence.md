# The prefix Post correspondence problem

An instance consists of a finite list of pairs $(u_i,v_i)$ of nonempty words over a finite alphabet, indexed by $1\le i\le n$. For a nonempty index word $s=i_1\cdots i_m$, write $u(s)=u_{i_1}\cdots u_{i_m}$ and $v(s)=v_{i_1}\cdots v_{i_m}$. Indices may repeat.

The *prefix Post correspondence problem* asks whether there are nonempty index words $s,t$ such that $u(s)=v(t)$ and either $s$ is a prefix of $t$ or $t$ is a prefix of $s$. The prefix may be the whole word. It is the **index words** that must be comparable; the two output words must be equal.

## Example

Jolivet and Kari take $(u_1,v_1)=(a,abb)$ and $(u_2,v_2)=(bb,aa)$. The index words $1211$ and $12$ give $u(1211)=abbaa=v(12)$. There is no ordinary Post correspondence solution: whichever index comes last, its two words have different last letters.

## Depends on

- [Dominoes](../../post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../post-correspondence-problem/nonempty-words.md)

## Proof depends on

None.

## Sources

- T. Jolivet and J. Kari, [“Undecidable properties of self-affine sets and multi-tape automata”](https://doi.org/10.1007/978-3-662-44522-8_30), *MFCS 2014*, LNCS 8634, pp. 352–364; [arXiv:1401.0705v2](https://arxiv.org/abs/1401.0705v2), §2.2, definition and example immediately before Lemma 2.3.

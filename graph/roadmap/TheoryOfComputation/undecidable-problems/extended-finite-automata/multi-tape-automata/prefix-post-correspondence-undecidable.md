# The prefix Post correspondence problem is undecidable

No algorithm decides, given pairs $(u_1,v_1),\ldots,(u_n,v_n)$ of nonempty words over a finite alphabet, whether two nonempty index words, one a prefix of the other, yield the same word when the first is read using the $u_i$ and the second using the $v_i$.

## Proof sketch

Jolivet and Kari reduce ordinary Post correspondence with nonempty words to this problem. They introduce two fresh symbols, $\#$ and $\ast$. For $w=x_1\cdots x_k$, write $D(w)=x_1\ast x_2\ast\cdots\ast x_k$. For each original pair $(u_i,v_i)$ they give a starting pair and a continuation pair:

$$
(\#D(u_i),\;\#D(v_i)\ast),\qquad (\ast D(u_i),\;D(v_i)\ast).
$$

There is also one terminal pair $(\ast\#,\#)$. An ordinary solution uses the starting pair for its first index, continuation pairs for the rest, and then the terminal pair. Conversely, if a prefix solution exists, one can choose one of this form. In that solution the terminal pair ends both index words at the same position. Removing the markers gives a solution with identical index words in the original instance.

## Depends on

- [The prefix Post correspondence problem](prefix-post-correspondence.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Binary Post correspondence with nonempty words is undecidable](nonempty-binary-post-correspondence-undecidable.md)

## Sources

- T. Jolivet and J. Kari, [“Undecidable properties of self-affine sets and multi-tape automata”](https://doi.org/10.1007/978-3-662-44522-8_30), *MFCS 2014*, LNCS 8634, pp. 352–364; [arXiv:1401.0705v2](https://arxiv.org/abs/1401.0705v2), Lemma 2.3 and its proof.

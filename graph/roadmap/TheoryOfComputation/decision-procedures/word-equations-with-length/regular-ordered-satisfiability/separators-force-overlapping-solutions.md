# Separators force overlapping solutions

In the equation associated to a programmed rewriting instance, replace each variable by three distinct variables with two fresh-constant separators. Ordinary satisfiability of the resulting equation is equivalent to existence of an overlapping solution of the original one.

Let $\alpha_\mu=\beta_\mu$ be the [equation with marker $\#$](overlapping-equation-of-programmed-rewriting.md) for an instance with $r$ rules. Replace both occurrences of each $x_i$, for $1\le i\le r+1$, by the same block $B_i=y_{3i-2}\#y_{3i-1}\#y_{3i}$, with all $3(r+1)$ variables $y_j$ distinct. The result is

$$\left(\prod_{i=1}^r B_iw_i\right)B_{r+1}\#u_{\mathrm{end}}=\#u_{\mathrm{start}}\left(\prod_{i=1}^r B_iw'_i\right)B_{r+1}.$$

This equation has nonempty sides with identical lists of variables, without repetition on either side. Its length in symbols is $O(|\alpha_\mu\beta_\mu|)$, and it has an ordinary solution, over the same constants as $\alpha_\mu=\beta_\mu$, if and only if $\alpha_\mu=\beta_\mu$ has an overlapping solution. In particular, the block separators reuse the one fresh constant; they are not new constants per rule.

## Depends on

- [The overlapping equation of a programmed rewriting instance](overlapping-equation-of-programmed-rewriting.md)
- [Is Strictly Regular Ordered iff](../is-strictly-regular-ordered-iff.md)

## Proof depends on

None.

## Proof outline

In a solution of the new equation let $H_i$ be the image of $B_i$. This solves the original equation with $h(x_i)=H_i$, and each $H_i$ contains at least two markers. For a rule $i$, the right prefix ending at $H_i$ has one more marker than the left prefix ending just after $H_iw_i$. Both are prefixes of the same word. The last marker of the left prefix aligns with the penultimate marker of the right prefix, which lies inside its $H_i$. The right prefix thus extends the left by a word $z_i$, and the trailing $w_iz_i$ lies after that aligned marker inside the right occurrence of $H_i$. These are the overlap conditions.

Conversely, in an overlapping solution write $H_i=h(x_i)$, $v_1=\#u_{\mathrm{start}}$ and $v_{i+1}=z_iw'_i$. Cancelling prefixes in the overlap conditions gives $v_iH_i=H_iw_i z_i$; the ends give $v_{r+1}H_{r+1}=H_{r+1}\#u_{\mathrm{end}}$. Each $v_i$ has exactly one marker, by counting markers in these equalities starting with $v_1$. Replacing each $H_i$ by $v_i^2 H_i$ preserves the equalities with the same $z_i$, and preserves the required suffixes. Each new image can therefore be split at two markers into the three variable images of its block. The two constructions also work for zero rules, in which case there is one block and no overlap condition.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, “The Hardness of Solving Simple Word Equations,” MFCS 2017, LIPIcs 83, Article 18, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Sections 1 and 3, Definition 8 and Lemma 9, p. 18:6. The explicit block construction for the published lemma is in the authors' appendix, [arXiv:1702.07922v2](https://arxiv.org/abs/1702.07922v2), proof of Lemma 6.

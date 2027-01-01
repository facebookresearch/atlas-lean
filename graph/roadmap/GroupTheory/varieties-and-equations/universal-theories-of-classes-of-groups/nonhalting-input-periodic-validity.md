# A nonhalting input gives a sentence valid in every periodic group

**Lemma (periodic-quotient step in the proof of Kharlampovich, Myasnikov and Sapir, Theorem 6.1).** Let $G$ be a group given by a finite presentation with the distinguished generators of the input-sentence construction. Fix an integer $\epsilon\ge0$, representing the input starting in state $1$ with counters $(\epsilon,0,1,0)$, and let $w(\epsilon)$ and $\sigma_\epsilon$ be its word and sentence. Let $T$ be a normal subgroup of $G$ containing the state generators $s_0,\dots,s_N$, where $0,\dots,N$ are the state labels. For a state $i$ in this range and nonnegative integers $k_1,k_2,k_3,k_4$, write the marked configuration word as

$$
C_i(k_1,k_2,k_3,k_4)=s_i\ast a_1^{(k_1)}\ast a_2^{(k_2)}\ast a_3^{(k_3)}\ast a_4^{(k_4)}\ast A_1\ast A_2\ast A_3\ast A_4.
$$

For a periodic quotient $H$ of $G$ (one in which every element has finite order), write bars for images in $H$. The word operations in $H$ use the images $\bar a_j,\overline{a_j'},\bar A_j$ in place of $a_j,a_j',A_j$ in the defining formulas, for $1\le j\le4$.

Assume the following for each such quotient $H$:

1. There is an integer $D>0$ such that $x\ast\bar a_3^{(D)}=x\ast\bar a_3^{(2D)}$ for every $x\in\bar T$.
2. For that $D$, some state $i$ and nonnegative first and second counter values $k_1,k_2$ satisfy $\overline{w(\epsilon)}=\bar C_i(k_1,k_2,D,0)=\bar C_i(k_1,k_2,2D,D)$. For the same state and counter values, assume also $\bar C_i(k_1,k_2,D,D)=\bar C_i(k_1,k_2,0,0)=1$.

The word equalities in the second hypothesis state the simulation steps used in the nonhalting case: reach third counter $D$ with the fourth counter zero, obtain last two counters $(2D,D)$, reduce equal last counters $(D,D)$ to $(0,0)$, and annihilate the word with both last counters zero. Under these hypotheses, every periodic group satisfies $\sigma_\epsilon$.

**Proof.** In a periodic quotient $H$, set $x=\bar s_i\ast\bar a_1^{(k_1)}\ast\bar a_2^{(k_2)}$. This element lies in $\bar T$: the initial state generator lies there, and each increment operation on an element of $\bar T$ is a product of conjugates of that element and its inverse. Apply the repetition identity to $x$, then apply $\ast\bar a_4^{(D)}$ and the same four marker operations to both sides. This gives $\bar C_i(k_1,k_2,2D,D)=\bar C_i(k_1,k_2,D,D)$. The second hypothesis now gives $\overline{w(\epsilon)}=1$.

In an arbitrary periodic group, any tuple satisfying the defining relators of $G$ generates a homomorphic image of $G$ that is itself periodic. The calculation makes $w(\epsilon)$ equal to the identity on that tuple. A tuple not satisfying the relators already satisfies the implication, so the universal sentence holds.

## Depends on

- [The universal sentence attached to a machine input](machine-input-universal-sentence.md)

## Sources

- O. Kharlampovich, A. Myasnikov and M. Sapir, “Algorithmically complex residually finite groups”, Bulletin of Mathematical Sciences 7 (2017), no. 2, 309–352, https://doi.org/10.1007/s13373-017-0103-z; arXiv:1204.6506v5, Theorem 4.3(b) (p. 20) for the configuration words, Lemma 4.5 (p. 21) for the normal subgroup in the construction, and the proof of Theorem 6.1 (pp. 28–29), especially equation (17) and the ensuing word equalities on p. 29.

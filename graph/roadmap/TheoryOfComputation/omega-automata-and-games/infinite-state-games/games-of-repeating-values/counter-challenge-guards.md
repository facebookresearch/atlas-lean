# Boolean guards for challenging counter instructions

In the labeled, system-first game of Figueira, Majumdar and Praveen, the environment sees each instruction or *bis* label and supplies one Boolean value $b$. For either counter $c_k$, write $Z_k$ for the label test “the instruction tests $c_k$ for zero” and $D_k$ for “the instruction decrements $c_k$.” Both tests are false at a *bis* position. The paper defines two temporal guards on this label-and-bit word:

$$
\pi_{1,k}=b\mathbin{\mathsf U}\bigl(\neg b\land Z_k\land\mathsf X(\neg b\mathbin{\mathsf U}D_k)\bigr),
$$

$$
\pi_{2,k}=b\mathbin{\mathsf U}\bigl(\neg b\land D_k\land\mathsf X(\mathsf G b)\bigr).
$$

Here $\mathsf X$ means “at the next position” and $\mathsf G$ means “at every position from now on.” At position $i$, $P\mathbin{\mathsf U}Q$ holds exactly when there is a position $j\ge i$ where $Q$ holds and $P$ holds at every position $k$ with $i\le k<j$. The first guard starts a challenge at a zero test and looks ahead to a decrement of the same counter. The second marks a single decrement with a false bit and requires all later bits to be true. These are the guards of the challenges; the comparisons with the system's third data variable $z$ are separate from them.

## Depends on

- [Two-position encoding of counter instructions](two-position-counter-instructions.md)
- [The logic of repeating values and its games](logic-of-repeating-values-and-its-games.md)

## Proof depends on

None.

## Sources

- D. Figueira, A. Majumdar and M. Praveen, [“Playing with Repetitions in Data Words Using Energy Games”](https://arxiv.org/pdf/1802.07435v7), *Logical Methods in Computer Science* 16(3):1 (2020), §2, Table 1 (temporal semantics); §6, pp. 1:26–1:27 (the two challenges), p. 1:28 (the displayed formulas for $\pi_1$ and $\pi_2$, given for $k=x$ and likewise for $k=y$).

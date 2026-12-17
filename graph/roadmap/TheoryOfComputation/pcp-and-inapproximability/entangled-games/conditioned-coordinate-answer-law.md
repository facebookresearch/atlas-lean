# Local measurements recover the conditioned coordinate answer law

In the shared branch-state construction for a fixed repeated strategy, fix $i\in[n]\setminus C$ and values $\omega,a_C,b_C$ of the reveal record and checked answers. Write $A_i,B_i$ for the players’ answers at coordinate $i$. There are local POVMs $(P_x^a)_{a\in A}$ and $(Q_y^b)_{b\in B}$, each indexed by its player’s coordinate question and allowed to depend on the fixed data, such that for every pair $(x,y)$ with positive probability of the event $D=\{\Omega_{-i}=\omega,\ X_i=x,\ Y_i=y,\ \mathbf A|_C=a_C,\ \mathbf B|_C=b_C\}$ and every $(a,b)\in A\times B$,

$$
\Pr(A_i=a,\ B_i=b\mid D)=\left\langle\Psi_{\omega,x,y,a_C,b_C},\ (P_x^a\otimes Q_y^b)\Psi_{\omega,x,y,a_C,b_C}\right\rangle.
$$

For the fixed data, the same $P_x$ works for all compatible $y$, and the same $Q_y$ works for all compatible $x$. The POVMs act on the entire local spaces; the checked-answer effects need not be invertible.

## Depends on

- [Finite entangled games and threshold repetition values](finite-entangled-threshold-value.md)
- [Coarse-grained measurements for checked answers](checked-answer-coarse-grained-povm.md)
- [Shared branch state for fixed checked answers](checked-answer-branch-state.md)

## Proof depends on

None.

## Sources

- Henry Yuen, "A Parallel Repetition Theorem for All Entangled Games", ICALP (2016), LIPIcs 55, Article 77, doi:10.4230/LIPIcs.ICALP.2016.77, Section 3.2, Lemma 7, p. 77:9; Sections 3.3–3.4, fine-grained measurements and proof, pp. 77:11–77:12.

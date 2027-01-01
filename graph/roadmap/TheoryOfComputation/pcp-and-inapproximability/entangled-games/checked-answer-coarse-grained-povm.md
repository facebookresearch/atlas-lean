# Coarse-grained measurements for checked answers

Fix a finite-dimensional strategy for $n\ge 1$ parallel copies of a finite two-player entangled game with answer sets $A,B$. Let $\mathbf X=(X_j)_{j\in[n]}$ and $\mathbf Y=(Y_j)_{j\in[n]}$ be the question vectors, formed by drawing the $n$ pairs independently from the game’s question law, where $[n]=\{1,\ldots,n\}$. Write $E_{\mathbf x}^{\mathbf a}$ and $F_{\mathbf y}^{\mathbf b}$ for the local measurement effects at question vectors $\mathbf x,\mathbf y$ and answer vectors $\mathbf a\in A^n,\mathbf b\in B^n$. Fix $C\subsetneq[n]$ and $i\in[n]\setminus C$. The record $\Omega_{-i}$ contains both questions at every $j\in C$. At each $j\in[n]\setminus(C\cup\{i\})$, an independent fair coin, independent of the play, selects one player; the record contains the selected player’s label and question. It contains neither question at $i$.

For each conditioning event of positive probability, the checked-answer effects are

$$
M_{\omega,x}^{a_C}=\mathbb E\!\left[\sum_{\mathbf a:\,\mathbf a|_C=a_C}E_{\mathbf X}^{\mathbf a}\,\middle|\,\Omega_{-i}=\omega,\ X_i=x\right],\qquad
N_{\omega,y}^{b_C}=\mathbb E\!\left[\sum_{\mathbf b:\,\mathbf b|_C=b_C}F_{\mathbf Y}^{\mathbf b}\,\middle|\,\Omega_{-i}=\omega,\ Y_i=y\right].
$$

Here restriction to $C$ keeps precisely the entries indexed by $C$. The outcomes $a_C\in A^C$ and $b_C\in B^C$ are answer families on $C$, including the unique empty family if $C=\varnothing$. For each fixed local conditioning event the effects are positive semidefinite and sum, over the corresponding checked answers, to the identity on that player’s space.

## Depends on

- [Finite entangled games and threshold repetition values](finite-entangled-threshold-value.md)

## Proof depends on

None.

## Sources

- Henry Yuen, "A Parallel Repetition Theorem for All Entangled Games", ICALP (2016), LIPIcs 55, Article 77, doi:10.4230/LIPIcs.ICALP.2016.77, Section 3.1, p. 77:8, and Section 3.3, coarse-grained measurements, p. 77:11.

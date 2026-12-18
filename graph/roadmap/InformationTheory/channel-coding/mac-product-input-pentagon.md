# Rate pentagon for a fixed product input law on a two-user MAC

Consider a two-user discrete memoryless multiple-access channel (MAC) with finite nonempty input
alphabets $\mathcal A,\mathcal B$ and finite nonempty output alphabet $\mathcal Y$. For each input pair $(a,b)$,
$W(\cdot\mid a,b)$ is a probability law on $\mathcal Y$. Fix probability laws $P_A$ on $\mathcal A$
and $P_B$ on $\mathcal B$. The inputs are independent, so one use of the channel gives the law

$$
\Pr\{A=a,B=b,Y=y\}=P_A(a)P_B(b)W(y\mid a,b).
$$

The **rate pentagon** $\mathcal P_W(P_A,P_B)$ consists of the real rate pairs $(R_1,R_2)$ satisfying

$$
\begin{aligned}
0 &\le R_1 \le I(A;Y\mid B),\\
0 &\le R_2 \le I(B;Y\mid A),\\
R_1+R_2 &\le I((A,B);Y).
\end{aligned}
$$

All three information quantities use this same law and base-two logarithms. The first two bounds
condition on the other sender's input; the last treats the two inputs as a single pair. Rates are in
bits per channel use. The inequalities include their boundaries, and the term *pentagon* does not
require five distinct sides. The input laws may assign probability zero to some symbols.

## Depends on

- [Two-user discrete memoryless multiple-access channel and its capacity region](two-user-discrete-memoryless-multiple-access-channel-and-its.md)
- [Conditional mutual information of a finite joint law](../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)
- [Mutual information of a finite joint law](../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Proof depends on

None.

## Sources

- Y. Polyanskiy and Y. Wu, *Lecture Notes on Information Theory*, MIT 6.441, Spring 2016,
  [§26.1, Theorem 26.1, first pentagon display following (26.2), p. 269, and §26.2, Lemma 26.1, p. 270](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf#page=269)
  for the bounds and product law; see also p. 9 for units, Definitions 2.3 and 2.4, pp. 23 and 27,
  for the information quantities, and §27.2, pp. 275–276, for a redundant sum constraint.

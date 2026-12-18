# Presented integer linear recurrence sequences

A *presentation* of an integer linear recurrence sequence consists of an order $k \ge 1$ and two lists of integers: the recurrence coefficients $a_1, \ldots, a_k$ and the initial values $u_0, \ldots, u_{k-1}$. The sequence it *presents* is the unique integer sequence $(u_n)_{n \ge 0}$ with these initial values and

$$u_{n+k} = a_1 u_{n+k-1} + a_2 u_{n+k-2} + \cdots + a_k u_n \qquad (n \in \mathbb{N}).$$

An integer linear recurrence sequence is a sequence presented in this way.

## Remarks

Every presented sequence is a [C-finite integer sequence](is-integer-cfinite-sequence.md): it is the case of that definition in which the recurrence holds from the start, with offset $q = 0$, $p = k$ and $c_i = a_{k-i}$. Decision problems on recurrences, such as [the Skolem problem](../the-skolem-problem.md) and the definition of [Skolem sets](../universal-skolem-set-definition.md), take a presentation as their input.

## Depends on

- [C-finite integer sequences](is-integer-cfinite-sequence.md)

## Sources

- F. Luca, J. Ouaknine and J. Worrell, [*A Universal Skolem Set of Positive Lower Density*](https://doi.org/10.4230/LIPIcs.MFCS.2022.73), MFCS 2022, LIPIcs 241, Section 1, equation (1) and the sentence after it (p. 73:1).

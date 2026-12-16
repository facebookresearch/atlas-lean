# One LP tests simultaneous support requirements

For finite players and finite action
sets with an explicit rational utility table, fix allowed joint profiles $U$ and a finite family
$F$ of joint-profile events. Some correlated equilibrium of the cost table $-u$ assigns zero
to profiles outside $U$ and positive mass to every event in $F$ exactly when the following LP
has a positive optimum. Keep the same obedience and zero-coordinate constraints, and maximize
$t$ subject to $0≤t≤1$ and $t≤\sum_{s\in e}p(s)$ for each $e∈F$. Singleton events test
individual profiles; all profiles recommending a given action form the event for that action.

## Sources

- Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §§4.2.4 and 4.6, Theorem 4.6.1, p. 114. This one-query reduction for simultaneous event inclusion and support containment is proved here.

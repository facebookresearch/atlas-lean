# A bounded positivity test for a multiple in an open interval

Let $g,s,t\in\mathbb Z$ with $g>0$. Put $L=s^2+t^2+2$ and $Z(y)=((y-1)g-s)(yg-t)$ for $y\in\mathbb Z$. Then

$$
(\exists z\in\mathbb Z:\ s<zg<t)\quad\Longleftrightarrow\quad \forall y\in\mathbb Z:\ -L<y\le L\ \Longrightarrow\ \bigl((y-1)g>s\ \lor\ yg<t\bigr).
$$

If $t-s\le g$, the equivalent test is

$$
(\exists z\in\mathbb Z:\ s<zg<t)\quad\Longleftrightarrow\quad \forall y\in\mathbb Z:\ -L<y\le L\ \Longrightarrow\ Z(y)>0.
$$

Outside the tested range, $Z(y)>0$ for every integer $y\le -L$ and every integer $y>L$, without any hypothesis on $t-s$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Yuri Matiyasevich and Julia Robinson, *Two Universal 3-Quantifier Representations of Recursively Enumerable Sets*, Teoriya Algorifmov i Matematicheskaya Logika (1974), pp. 112–123, [English translation](https://arxiv.org/abs/0802.1052v1), §6, Lemma 3, the product test following (28), and (29).

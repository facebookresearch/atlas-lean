# The canonical form and simple reflections of a Coxeter matrix

For a Coxeter matrix $(m_{st})_{s,t\in S}$, take a real vector space with basis $(e_s)_{s\in S}$. Use the symbol $\infty$ for an omitted pair relation. The canonical symmetric bilinear form $B$ has basis entries

$$
B(e_s,e_t)=\begin{cases}-\cos(\pi/m_{st})&m_{st}<\infty,\\-1&m_{st}=\infty.\end{cases}
$$

The associated simple reflection on this space is the linear operator $\sigma_s(v)=v-2B(v,e_s)e_s$.

## Expansion

Statement prerequisites:

- [Coxeter matrix, Coxeter group and Coxeter system](../finite-generation-and-presentation/generators-and-relations/coxeter-system.md)
- [Every vector space has a basis](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)
- [Reflection attached to a vector and a linear form](../../../LinearAlgebra/linear-maps-and-duality/linear-reflections/reflections/reflection.md)

## Sources

Source: J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01 (2025), Chapter 2, construction in the proof of Theorem 2.16, p. 40; see also Chapter 1, Example 1.8, p. 10, for bilinear forms.

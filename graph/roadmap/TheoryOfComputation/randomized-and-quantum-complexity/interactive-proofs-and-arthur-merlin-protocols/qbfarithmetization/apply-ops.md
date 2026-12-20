# Applying a list of operators

For operators $O_1, \dots, O_k$ (head first),
`applyOps [O₁, …, Oₖ] f` is $O_1 (O_2 (\cdots (O_k f)))$; the empty list gives $f$.

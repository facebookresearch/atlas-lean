# Normalization Correct

For every concept `C`, `normalize p true C` returns a concept in NNF that holds at exactly the
same elements as `C` in every interpretation, and its work count is at most `8 * conceptSize C`.
The concept name `p` supplies truth and falsity as `p ⊔ ¬p` and `p ⊓ ¬p`.

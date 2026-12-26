import Headline.Solution

/-
One `#print axioms` line for each theorem in config.json. Every report must be a subset of
{propext, Classical.choice, Quot.sound}. The hypothesis `BellChueluechaWarnke` of `main` is not an
axiom, so it does not appear in this output.

Run: lake env lean comparator/Headline/axiom-audit.lean
-/

#print axioms Headline.main
#print axioms Headline.lower_half

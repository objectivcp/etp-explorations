# Open order-3 questions

The ETP decided every implication between two of its laws. This page is about implications whose premise has several laws: do laws P1, …, Pk together imply a law r? It lists those between laws of order at most 3 that are still open, with neither a proof nor a countermodel known. They come from an exploration of these laws by attribute exploration, a method of formal concept analysis that goes through the candidate implications in a fixed order and settles each with provers and model finders, using every magma found so far. The exploration covers 149 laws, one from each of the 146 ETP classes of laws of order at most 3. Three classes contain the duals of their laws but no law equal to its own dual; for these, a law and its dual are both included (E14 and E29, E66 and E281, E332 and E387).

## Reading the list

A question asks whether the laws of its premise together imply the laws of its conclusion; ∧ joins laws that hold together. Laws are numbered and written as in the ETP. The proved implications are the ETP's implications between two laws and the implications the exploration proved, with their duals; they are listed in `data/order3/implications.json` of etp-explorations. The closure of a set of laws is the set of the 149 laws that follow from it by the proved implications. A premise is shown minimal, with no law that follows from the others; its closure is not shown. A conclusion shows an irredundant set of the laws that are open under the premise, one that with the premise implies all of them; [`order3_open_implications.md`](order3_open_implications.md) lists all of them.

The questions are the fewest implications such that an implication is open exactly when it follows from them and the proved implications together but not from the proved implications alone. There are 74; the dual of a question is open too, and 39 are listed, one of each pair of duals. A question whose premise has a closure equal to its own dual is marked self-dual (4 of them): it is its own dual, however its conclusion is written. A question is settled by a proof of each law of its conclusion, or by a magma, finite or infinite, that satisfies the premise and violates a law of the conclusion. A refutation can leave questions with larger premises in its place, those that the question implied. If you settle a question, or any implication of [`order3_open_implications.md`](order3_open_implications.md), please open an issue at https://github.com/objectivcp/etp-explorations/issues with the proof or with the magma's operation table, which can be checked mechanically.

Marks after a law of a conclusion:

- **24**: no magma of size 2 to 24 satisfies the premise and violates the law (Mace4 searched them all);
- **100**: the same for sizes 2 to 100;
- *new*: the law did not get the further searches made on what the first three runs left open (see below), because it was not then a law of the conclusion of a question with this premise.

The questions are grouped by ten hard laws, E65, E118, E124, E63, E73 and their duals E261, E229, E206, E271 and E274. From each of these five laws, the ETP refuted some implications with an infinite magma built for that law: the Asterix construction for E65, greedy constructions for E118 and E124, and constructions written by hand for E63 and E73 (in the ETP's Lean files `Asterix.lean`, `Generated/Greedy` and `ManuallyProved`). A question is listed under the first heading whose laws the closure of its premise contains; a note after it names the hard laws of that closure that its premise does not show. 30 of the 39 listed questions have a hard law in the closure of their premise; the other 9 come last.


## Premise implies E65 (Asterix), or its dual E261

1. E48: `x = x ◇ (x ◇ (x ◇ y))` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E102: `x = x ◇ ((x ◇ y) ◇ y)`
2. E49: `x = x ◇ (x ◇ (y ◇ x))` ∧ E65: `x = y ◇ (x ◇ (y ◇ x))` ⇒ E39: `x ◇ x = y ◇ x` **100**
3. E53: `x = x ◇ (y ◇ (x ◇ y))` ∧ E55: `x = x ◇ (y ◇ (y ◇ x))` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E159: `x = (x ◇ y) ◇ (y ◇ x)`
4. E53: `x = x ◇ (y ◇ (x ◇ y))` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E4: `x = x ◇ y` *new*
5. E55: `x = x ◇ (y ◇ (y ◇ x))` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E53: `x = x ◇ (y ◇ (x ◇ y))`
6. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ⇒ E5: `x = y ◇ x` **24**
7. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` ⇒ E26: `x = (x ◇ y) ◇ y`
8. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E228: `x = (y ◇ (y ◇ x)) ◇ x` ⇒ E270: `x = ((y ◇ x) ◇ x) ◇ x`
9. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E43: `x ◇ y = y ◇ x` (self-dual)
10. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E264: `x = ((x ◇ y) ◇ y) ◇ y` ⇒ E117: `x = y ◇ ((x ◇ y) ◇ x)`
11. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E364: `x ◇ x = (y ◇ x) ◇ x` ⇒ E55: `x = x ◇ (y ◇ (y ◇ x))`
12. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` ⇒ E375: `x ◇ y = (x ◇ x) ◇ y` **24**

## Premise implies E118, E124 (greedy constructions), or their duals E229, E206

13. E75: `x = y ◇ (y ◇ (y ◇ x))` ∧ E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E280: `x = ((y ◇ y) ◇ x) ◇ x` ⇒ E43: `x ◇ y = y ◇ x` *new* (premise also implies E274)
14. E75: `x = y ◇ (y ◇ (y ◇ x))` ∧ E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E375: `x ◇ y = (x ◇ x) ◇ y` ⇒ E43: `x ◇ y = y ◇ x` *new* (premise also implies E274)
15. E101: `x = x ◇ ((x ◇ y) ◇ x)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ⇒ E4: `x = x ◇ y`
16. E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ⇒ E53: `x = x ◇ (y ◇ (x ◇ y))`
17. E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ∧ E209: `x = (x ◇ (y ◇ x)) ◇ y` ⇒ E4: `x = x ◇ y` **24**
18. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ⇒ E222: `x = (y ◇ (x ◇ y)) ◇ y`
19. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E280: `x = ((y ◇ y) ◇ x) ◇ x` ⇒ E222: `x = (y ◇ (x ◇ y)) ◇ y` *new* **100**
20. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E153: `x = (x ◇ x) ◇ (y ◇ x)` ⇒ E10: `x = x ◇ (y ◇ x)` **100**
21. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` ⇒ E206: `x = (x ◇ (x ◇ y)) ◇ y`
22. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` ⇒ E10: `x = x ◇ (y ◇ x)`
23. E125: `x = y ◇ ((y ◇ x) ◇ y)` ∧ E283: `x = ((y ◇ y) ◇ y) ◇ x` ⇒ E212: `x = (x ◇ (y ◇ y)) ◇ y` *new* ∧ E264: `x = ((x ◇ y) ◇ y) ◇ y` *new* (premise implies E73, E229)

## Premise implies E63, E73 (constructed by hand), or their duals E271, E274

24. E50: `x = x ◇ (x ◇ (y ◇ y))` ∧ E63: `x = y ◇ (x ◇ (x ◇ y))` ⇒ E53: `x = x ◇ (y ◇ (x ◇ y))`
25. E56: `x = x ◇ (y ◇ (y ◇ y))` ∧ E63: `x = y ◇ (x ◇ (x ◇ y))` ⇒ E26: `x = (x ◇ y) ◇ y`
26. E63: `x = y ◇ (x ◇ (x ◇ y))` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` ⇒ E2: `x = y` **24**
27. E63: `x = y ◇ (x ◇ (x ◇ y))` ∧ E271: `x = ((y ◇ x) ◇ x) ◇ y` ⇒ E43: `x ◇ y = y ◇ x` (self-dual)
28. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E99: `x = x ◇ ((x ◇ x) ◇ x)` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)`
29. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)`
30. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)`

## Other premises

31. E49: `x = x ◇ (x ◇ (y ◇ x))` ∧ E260: `x = ((x ◇ y) ◇ x) ◇ x` ⇒ E10: `x = x ◇ (y ◇ x)` (self-dual)
32. E55: `x = x ◇ (y ◇ (y ◇ x))` ∧ E102: `x = x ◇ ((x ◇ y) ◇ y)` ∧ E325: `x ◇ y = x ◇ (y ◇ x)` ⇒ E105: `x = x ◇ ((y ◇ x) ◇ y)` *new*
33. E55: `x = x ◇ (y ◇ (y ◇ x))` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E209: `x = (x ◇ (y ◇ x)) ◇ y` ⇒ E26: `x = (x ◇ y) ◇ y`
34. E75: `x = y ◇ (y ◇ (y ◇ x))` ∧ E209: `x = (x ◇ (y ◇ x)) ◇ y` ⇒ E261: `x = ((x ◇ y) ◇ x) ◇ y`
35. E75: `x = y ◇ (y ◇ (y ◇ x))` ∧ E212: `x = (x ◇ (y ◇ y)) ◇ y` ⇒ E99: `x = x ◇ ((x ◇ x) ◇ x)`
36. E102: `x = x ◇ ((x ◇ y) ◇ y)` ∧ E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E325: `x ◇ y = x ◇ (y ◇ x)` ⇒ E55: `x = x ◇ (y ◇ (y ◇ x))` *new*
37. E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E209: `x = (x ◇ (y ◇ x)) ◇ y` ⇒ E26: `x = (x ◇ y) ◇ y`
38. E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` ⇒ E127: `x = y ◇ ((y ◇ y) ◇ x)`
39. E212: `x = (x ◇ (y ◇ y)) ◇ y` ∧ E281: `x = ((y ◇ y) ◇ x) ◇ y` ∧ E283: `x = ((y ◇ y) ◇ y) ◇ x` ⇒ E73: `x = y ◇ (y ◇ (x ◇ y))` (self-dual)

## How the questions were searched

The exploration ran four times on these laws, each run starting from the proofs and magmas of the earlier ones. The first three accepted provisionally an implication that no tool could decide; when such an implication was refuted later, the next run resumed from there. The fourth, in reject mode, rejected such an implication tentatively instead and went on without assuming it. The list is computed from what is known now: the implications proved and the magmas found by all the runs and by the searches below.

During the fourth run, on every question, for each law r of its conclusion, with the premise closed under the proved implications: Vampire 10 s to prove r and 60 s for a model violating it, the E prover 2 s and Prover9 5 s to prove r, and Mace4 120 s for a model violating a law of the conclusion.

What the first three runs left open was also tried as follows; the laws marked *new* were not (7 of the listed questions have such a law, the other 32 none):

- Mace4 on the premise and not r, sizes 2 to 24, 300 s (**24** where it exhausted all sizes);
- Vampire 5.1.0 `--mode casc`, 60 s on 8 cores (not on questions 3, 5, 33 and 37, which first appeared in the second or third run); the E prover 3.2.5 and Prover9, 120 s each;
- Knuth–Bendix completion of the premise, 120 s, on most of them (it completed none);
- linear and affine models x◇y = ax + by + c mod n, n ≤ 100;
- Vampire `--mode casc` 600 s, Vampire `--schedule casc_sat` 300 s and the E prover `--auto-schedule` 300 s, one core each.

Then on every question, for each law r of its conclusion, with the premise closed under the proved implications, one core each: Vampire `--mode casc` 1 h; Mace4 1 h, trying sizes from 2 (from 25 where it had exhausted sizes 2 to 24) up to 100, which within the hour got to sizes 9 to 41, ruling out every smaller size, or exhausted all sizes up to 100 where marked **100**; the E prover `--auto-schedule` 30 min; and Vampire `--schedule casc_sat` 30 min. Mace4 found a magma of size 25 whose laws among the 149 are exactly the closure of E75, E167 and E264, which settled one more question. Knuth–Bendix completion, with the Knuth–Bendix order and two lexicographic path orders, 600 s each, then completed none of the 157 closed premises that had an open law at the time, among them all those that have one now.

A rerun of the fourth run on a server with 32 cores asked the same questions and proved the same implications: in reject mode, a question refuted and a question rejected tentatively affect the later questions alike. Its model searches found a magma of size 16 whose laws among the 149 are exactly the closure of E222 and E280, where the run here had found none. The hour-long Mace4 search on that question had stopped at size 15. This settled one more question; questions with larger premises that it implied are listed in its place. The searches of the previous paragraph, run on these too, found nothing.

Then Mace4, 1 h with sizes 2 to 100, on each of the other 41 closed premises up to duality of [`order3_open_implications.md`](order3_open_implications.md), those of no question: on each law of an irredundant set of its open laws, one that with the premise implies all of them, so that a magma of the premise violating any open law would violate one of the laws searched; 46 searches in all. It found nothing, and exhausted all sizes in 6 of the searches, marked **100** there.


## All open implications and the number of theories

Every open implication follows from the questions and the proved implications. Those with a single law as conclusion, with the premise closed under the proved implications, number 2,870 (1,436 up to duality), with 155 different closed premises (80 up to duality). [`order3_open_implications.md`](order3_open_implications.md) lists each of these premises up to duality with all its open laws, and [`order3_open_implications.json`](order3_open_implications.json) lists all of them. That list only shrinks as implications are decided, while refuting a question here can bring in questions with larger premises in its place. The fourth run asked each of these implications and rejected it tentatively; 193 other such implications that it rejected tentatively have since been refuted by finite magmas found after it.

A theory here is a set of these laws that is exactly the set of the 149 laws some magma satisfies. Of the 3,867 sets closed under the proved implications, 3,712 are known to be theories: every law outside the set fails in a known magma satisfying the set. The other 155 are the closed premises with an open law, so the number of theories is between 3,712 and 3,867.


## Lean

The proved implications and the finite magmas are checked in Lean, in the library `Order3` of etp-explorations. Two kinds of refutations are not: those by the free magma over a premise, which is infinite, certified instead by a convergent rewrite system for the premise (`data/order3/free_magmas.json` of etp-explorations), and those taken from the ETP's own refutations.


# Attribute exploration of ETP laws

Results of attribute exploration, a method of formal concept analysis, on families of laws of the [Equational Theories Project](https://github.com/teorth/equational_theories) (ETP). For each family, the exploration decides which implications between sets of its laws hold. An implication can have several premises and several conclusions, for example `E28, E43 => E2`. The exploration gives two things:

- **Implications.** Every implication that holds follows from these. They are proved in Lean.
- **Magmas.** Every implication that does not follow from them fails in one of these magmas. Each magma's facts are proved in Lean.

Laws are numbered and written as in the ETP. Numbers above 4694 follow the ETP's scheme (`scripts/find_equation_id.py`). The code that ran the explorations, and checks these results, is in [conceptual-exploration](https://github.com/objectivcp/conceptual-exploration).

## Case studies

| Case study | Laws | Assumed | Implications | New to the ETP | Magmas |
|---|---|---|---|---|---|
| `Order2` | 24 | — | 69 | 49 | 30 |
| `Order3` | 149 | — | 1,867 | 1,725 | 725 finite, 181 free |
| `OneVariable` | 31 | — | 99 | 92 | 1,672 finite, 3,858 free |
| `Semigroup4` | 248 | associativity (E4512) | 621 | 349 | 77 |
| `CommutativeSemigroup5` | 160 | associativity, commutativity (E4512, E43) | 201 | 190 | 17 |
| `Semigroup5` | 388 | associativity (E4512) | 1,701 | 1,607 | 216 |

Implications are counted with their duals.

- **`Order2`:** laws of order at most 2. Equivalent laws are grouped into classes, and one law per class is kept, except for the class of E14 and its dual E29, which keeps both. The set is closed under duality.
- **`Order3`:** laws of order at most 3. One law per ETP class is kept, except for three classes that keep a law and its dual: E14 and E29, E66 and E281, E332 and E387. So there are 149 laws for 146 classes. The set is closed under duality. Not all implications between them are decided: see [Open implications](#open-implications).
- **`OneVariable`:** all one-variable laws of order at most 4.
- **`Semigroup4`:** laws of order at most 4, up to equivalence for semigroups. The set has three parts:
  - the first law of each ETP class of the 653 right-associated laws;
  - their reversals;
  - associativity.
- **`CommutativeSemigroup5`:** laws of order at most 5 in commutative form.
  - Order at most 4: one law per class of laws equivalent for commutative semigroups, the classes coming from `Semigroup4`.
  - Order 5: all of them.
- **`Semigroup5`:** one law from each of the 380 classes of the 3,284 semigroup laws of order at most 5. The set is closed under reversal.

The order of a law is its number of operations.

**When a law is assumed,** the implications are about the magmas that satisfy it. So the implications of the semigroup case studies hold in all semigroups, and their magmas are semigroups. Under associativity, the dual of a law is its reversal.

**For `CommutativeSemigroup5`,** every law is equivalent to its dual, so its implications come without duals.

## Contents

```
data/<case study>/
  laws.txt              the laws: "N: law"
  implications.txt      the implications, one per line
  implications.json     the same, as {name, premise, conclusion, source, origin, new}
  magmas.txt            the magmas: Table, Satisfies, Refutes
  free_magmas.json      OneVariable, CommutativeSemigroup5 and Order3 only
  large_magmas.py, zulip_magmas.json, finite/
                        Order3 only, see Open implications
  finite_models.json, finite_models.py
                        Order3 only, see The finite case
open_questions/         the open implications of Order3
ExplorationLaws.lean    the 2,630 laws the ETP does not declare: equation N := ...
<CaseStudy>.lean, <CaseStudy>/
                        one Lean library per case study, in its own namespace
lakefile.toml           the ETP as a dependency, at commit 1aec8a7
```

## The implications

The implications form the canonical basis relative to the background, simplified. The background is closed under duality, and the basis is given up to duality.

- **Premises:** each premise is cut to the laws that the rest of it does not entail.
- **Conclusions:** each conclusion is cut to the laws that do not follow from the background, the other implications and their duals.

**Format.** Each implication is followed by its dual, unless the dual coincides with it:

```
[B3] E3: x = x ◇ x => E23: x = (x ◇ x) ◇ x   (background: ETP)
[B3^op] E3: x = x ◇ x => E8: x = x ◇ (x ◇ x)   (dual of B3)
[19] E28: x = (y ◇ x) ◇ x, E43: x ◇ y = y ◇ x => E2: x = y   (proved, new)
[19^op] E9: x = x ◇ (x ◇ y), E43: x ◇ y = y ◇ x => E2: x = y   (dual of 19, new)
```

**Background implications** were given to the exploration from the start. Each is labelled with its origin:

| Label | Case studies | Origin |
|---|---|---|
| `ETP` | `Order2`, `Order3`, `Semigroup4` | the ETP's implications between two laws |
| `equational reasoning` | `OneVariable` | derivations through laws of bounded order |
| `Semigroup4` | `CommutativeSemigroup5`, `Semigroup5` | the result of `Semigroup4` |

**`and reversal`** is added when a background implication also needs the reversals of the implications it comes from. The background is closed under the duality, which for semigroups is reversal. For example, the ETP has `E10 => E3322` (`x = xyx` gives `xy = xyzy`). Reversing it gives `E10 => E3326` (`xy = xzxy`), which holds in semigroups but not in all magmas. So `Semigroup4` has:

```
[B5] E10: … => E8: …, E432: …, E3326: …, E4269: …   (background: ETP and reversal)
```

The Lean files prove the background implications like all the others.

**`new`** marks an implication that the ETP's own implications do not give. That is, some law of its conclusion does not follow from any single law of its premise, nor from an assumed law, by chains of the ETP's implications and their duals (reversals, for semigroups). The chains can pass through any ETP law, not just the explored ones.

- **Several premises.** The ETP studies implications from one law, so implications with several premises are usually new.
- **Semigroups.** Associativity counts as a premise of every implication. So does commutativity in `CommutativeSemigroup5`.
- **Proved implications need not be new.** Nine proved implications of `Semigroup4` follow from ETP implications chained through laws outside the exploration, which its background did not include.

## Lean

```
lake exe cache get
lake build Order2 Order3 OneVariable Semigroup4 CommutativeSemigroup5
lake build Semigroup5
```

**Files in each library:**

| File | Contents |
|---|---|
| `Implications*.lean` | One theorem per implication with a single law as its conclusion, for example `Equation434_4512_implies_Equation437`. The proofs are chains of `rw`, made from Vampire's proofs, without automation. |
| `MagmaTables.lean`, `SemigroupTables.lean` | The magmas, as `finOpTable`. |
| `Magmas*.lean`, `Semigroups*.lean` | Their `Facts`, by `decideFin!`. Each lists the refuted laws, and enough satisfied laws for the implications to give the rest. |
| `SemigroupParts*.lean` | The laws satisfied in the larger semigroups, proved one value of the first variable at a time. |

**The implications and the Lean files.** The implications proved in the Lean files entail all those listed in `implications.txt`. Together with the facts, they give exactly the result: for every set of laws, the laws it implies are those satisfied in every magma that satisfies it.

That the Lean statements give exactly the result is checked by `verify.py --lean` in conceptual-exploration.

For `Order3`, every implication P ⇒ a between its laws, with a single law a as conclusion, is proved, refuted by a magma, or open. If it is open, [`open_questions/order3_open_implications.md`](open_questions/order3_open_implications.md) lists R ⇒ a or its dual, for a premise R that P implies, and that implies P, by the proved implications. So deciding the implications listed there would decide every implication between these laws. Some refutations need a free magma or one of five large finite magmas, which are not in Lean (see below). `verify.py --lean --free-rows --open` checks this.

**Axioms:**
- The implication theorems use no axioms.
- The facts use `propext`, `Classical.choice` and `Quot.sound`.
- Nothing uses `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`.

**Build cost.** `Semigroup5` takes far longer to build than the other five libraries together, most of it in `SemigroupParts*`. These decide, in parts, the laws of the larger semigroups that are too costly to decide at once. Lake runs one Lean process per core, and each may need up to about 5 GB of memory. With less memory, build those modules a few at a time, such as `lake build Semigroup5.SemigroupParts0 Semigroup5.SemigroupParts1`.

## Free magmas

**`OneVariable`.** Besides the finite magmas, the exploration used 3,858 infinite ones: the free magmas over the premises of its questions. The finite magmas alone do not refute every implication that fails.

- Each free magma is listed in `free_magmas.json` with its premise, its row and a convergent rewrite system. A law holds in the free magma if and only if its two sides have the same normal form.
- These rows are not in Lean.

**`CommutativeSemigroup5`.** The exploration used one infinite magma: the free commutative semigroup satisfying E53858. In its place, the magmas include a finite stand-in with the same row on all 160 laws:

- It is the free object of that variety on two generators, truncated: the monomials of degree at most 3 with no cube, plus a zero, 8 elements in all.
- It is in Lean like the other magmas.

**`Order3`.** Besides the finite magmas, the exploration used two kinds of rows that have no table:

- 181 free magmas over the premises of its questions;
- 20 rows from refutations in the ETP, such as E65 not implying E359.

Of these 201 rows, 82 refute an implication that no finite magma of the result refutes.

- **Stand-ins.** The other 119 rows are no longer needed: finite stand-ins found by Mace4 refute everything those rows refuted that no other finite magma does. 61 of the 725 magmas are such stand-ins, and they are in Lean like the other magmas.
- **Rewrite systems.** In `free_magmas.json`, 169 of the free magmas have a convergent rewrite system and its termination order:
  - `kbo`: the Knuth–Bendix order with all weights 1;
  - `lpo` or `lpo-rl`: the lexicographic path order, comparing the two arguments left to right or right to left.
  - A rule may rewrite to a constant `c0`, an element of the free magma: the single value of a term such as x◇(x◇x) when the premise makes it the same for every x.
- **What is left.** Every refutation that only these rows give is certified by a rewrite system or comes from the ETP.
- These rows are not in Lean.

## Open implications

The implications between the 149 laws of `Order3` that are neither proved nor refuted: 2,018 with a single law as conclusion, with 53 different premises up to duality. All of them hold in every finite magma. Infinite countermodels to 37 of them would, with their opposites, refute all the others.

- [`open_questions/order3.md`](open_questions/order3.md): these 37, the 53 premises, what was tried, and a comparison with the ETP Zulip topic [Conjunctions of rules with three or fewer operations](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations).
- [`open_questions/order3_open_implications.md`](open_questions/order3_open_implications.md): all open laws of each premise; [`open_questions/order3_open_implications.json`](open_questions/order3_open_implications.json): the same as data.

**Magmas from the Zulip topic.** 22 magmas posted there by Pace Nielsen, Bernhard Reinke and Bruno Le Floch refute 852 implications that the exploration had left open. `data/order3/zulip_magmas.json` says who posted each and which laws it satisfies. The 17 of size at most 243 are in `magmas.txt` and in Lean like the other magmas. The other five have sizes from 337 to 5,209 and are not in Lean; `large_magmas.py` builds them and checks their laws by brute force:

```
python3 data/order3/large_magmas.py data/order3/laws.txt
```

**Finite magmas.** `data/order3/finite` has the problems, in TPTP format, by which Vampire proves that the open implications hold in finite magmas.

## The finite case

`data/order3/finite_models.json` has 404 finite magmas that settle every implication between the 149 laws of `Order3` in finite magmas. An implication either fails in one of these magmas or its opposite, or follows from `implications.json` and 23 implications that hold in finite magmas only, with their duals. So exactly 3,755 sets of these laws are the set of laws satisfied by some finite magma.

- **Size.** No such collection has fewer magmas, counting a magma and its opposite as one. Each magma is the smallest we know with its set of laws; 363 have at most 16 elements.
- **Sources.** 53 magmas come from the Zulip topic, posted by Pace Nielsen (29), Bruno Le Floch (18) and Bernhard Reinke (6); each has its date and message number. 74 are in the ETP's data files, and the exploration found the other 277.
- **Constructions.** Eight magmas have no table. `large_magmas.py` builds five. The other three have 5^5, 5^5 and 5^10 elements and are given by the cycles of a permutation of differences. They are projections, found by us, of magmas with 5^6, 5^6 and 5^12 elements that Pace Nielsen posted; he also [reported](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/621021129) versions of the smaller sizes, found by Aristotle, but did not post them.
- **Finite-only implications.** Each has the source of its proof: the ETP (3), the Zulip topic (2) or a problem in `data/order3/finite` (18).
- **Lean.** 368 of the magmas are in Lean; `lean` gives the name.

The script checks the laws of every magma, that the collection is complete, and that no magma can be left out. It takes the implications as given. It needs only Python and runs in about a minute:

```
python3 data/order3/finite_models.py
```

## Use of AI

The scripts behind these results and much of the text were written with [Claude](https://claude.com/claude-code) (Anthropic), under the author's direction. Lean checks the implications and the magmas, except where this page says otherwise.

## License

[Apache 2.0](LICENSE), as the ETP.

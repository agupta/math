Gold Partition Conjecture v2.1.0
================================

Version DOI: 10.5281/zenodo.21865430
Concept DOI: 10.5281/zenodo.21576029
Previous immutable Release 2 DOI: 10.5281/zenodo.21696940
Manuscript: https://arxiv.org/abs/2607.23926

Release 2.1 adds a complete research atlas of every unlabeled poset on seven
or fewer elements: 2,450 isomorphism classes, one file per order, under 4 MB
in total.  The JSON Lines records include reversible label-independent
identifiers, exact pair probabilities, balance constants, majority relations,
cycle spectra, structural invariants, ordinal decompositions, dual joins, and
Gold Partition certificate classes.

Identifiers are unique across all seven files, so they may be concatenated and
queried as a single table.  Ordinal summand identifiers resolve into the
smaller orders.

Files
-----

gold-partition-conjecture-2.1.0-source.tar.gz
    Exact public source tree, including the atlas generator and independent
    validator.

gold-partition-conjecture-2.1.0.pdf
    The accepted Release 2 manuscript.  Release 2.1 changes data usability and
    cross-links, not the mathematical results in the paper.

poset-atlas-n1-v1.jsonl through poset-atlas-n7-v1.jsonl
    Complete atlases for orders 1 through 7, holding 1, 2, 5, 16, 63, 318,
    and 2045 records respectively.

poset-atlas-schema-v1.json
    JSON Schema for one atlas record.  It applies to every order.

poset-atlas-n1-v1-manifest.json through poset-atlas-n7-v1-manifest.json
    Per-order dataset identity, record count, SHA-256, identifier definition,
    and independently checked aggregate summaries.

SHA256SUMS.txt and MD5SUMS.txt
    Checksums of every upload listed above plus this README.

Scope
-----

This atlas is a complete small-order schema prototype.  It is not a sample of
order-14 posets.  The preserved order-14 shards contain aggregates and
selected witnesses rather than one record for every class.  The complete
order-14 computation archives remain frozen at
https://doi.org/10.5281/zenodo.21696940 and are not duplicated here.

Reproducibility
---------------

The source archive documents the nauty/genposetg build.  Rebuild each order
with scripts/build_poset_atlas.py and validate every row independently with
tests/validate_poset_atlas.py.  The validator regenerates the unlabeled
universe by adjoining maximal elements and enumerates all linear extensions;
it does not call the atlas builder's probability engine.  Then run
tests/check_atlas_cross_order.py, which checks the identifier references that
leave an order and cannot be verified one file at a time.

Rebuilds are deterministic: a second run is byte-identical, and each file's
SHA-256 is recorded in its manifest and in SHA256SUMS.txt.

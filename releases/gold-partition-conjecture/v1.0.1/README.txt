The Gold Partition Conjecture Holds through Fourteen Elements
Release 1.0.1 candidate
Concept DOI: 10.5281/zenodo.21576029

This is a corrected manuscript-and-reproducibility release.  It reports no
new computation and changes no order-14 result.  The order-14 shard archive
is byte-identical to the one deposited with version 1.0.0.

Changes from 1.0.0
------------------

* The manuscript has been revised for the first arXiv submission: its
  historical context now cites Kislitsyn, Fredman, and Linial; the statement
  of the Gold Partition property, its implication for the 1/3--2/3
  Conjecture, the scope relative to the order-13 mutual-rank census, and the
  verification discussion have been clarified.
* The public source archive now contains the complete release validation
  material used by the revised manuscript: the invariant pair-certificate
  aggregation rule, the portable third-party build-warning handling,
  differential-test sources, and the compact ablation and majority-regression
  records.
* The exact production classifier sources are unchanged:
  `src/gpc.c` SHA-256 `ec79469af12b3af7314cc9471a44e7fc454e99ef002da08393fa84098c47bbc3`
  and `src/poset_dp.h` SHA-256
  `87fb6bb1026e0d16362af4cfeb97d75ed82d761b3bce767d60849c86d0dd1295`.

Files
-----

gold-partition-conjecture-1.0.1.pdf
    The revised six-page manuscript.

gold-partition-conjecture-1.0.1-source.tar.gz
    The exact 26-file public source tree for this candidate.

gold-partition-conjecture-1.0.1-data.tar.gz
    The complete order-14 shard summaries, the order-10--13 regression
    ladder, checksum manifests, aggregate outputs, and concise build record.
    Its payload is byte-identical to version 1.0.0.

SHA256SUMS.txt
    Checksums for this README and the three payload files.

The source is also available at:
https://github.com/agupta/gold-partition-conjecture

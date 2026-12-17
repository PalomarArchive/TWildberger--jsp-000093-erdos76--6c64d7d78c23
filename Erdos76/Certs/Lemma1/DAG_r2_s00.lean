module

public import Erdos76.Lemma1RangeProps
public import Erdos76.Certs.Lemma1.Layers

@[expose] public section

namespace Erdos76.Certs.Lemma1

open Erdos76.CertStream Erdos76.Lemma1Checker

set_option maxRecDepth 200000

kernel_bool_true dag_r2_s00_c0 : verifyDAGWordChunk 2 12 12 0 2 layer2 layer3 (raw_nat_list [0x210000001, 0x3210000003, 0x2310000005, 0x1320000005, 0x21430000007, 0x3210000005, 0x3120000005, 0x2031000005, 0x1032000005, 0x43210000007, 0x42301000007, 0x41302000007, 0x40213000007, 0x325410000009])

theorem dag_r2_s00_ok : DAGRangeVerified 2 12 12 layer2 layer3 0 2 :=
  (dagRangeVerified_of_chunk dag_r2_s00_c0)

end Erdos76.Certs.Lemma1

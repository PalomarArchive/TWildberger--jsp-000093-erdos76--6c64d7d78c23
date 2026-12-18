module

public import Erdos76.Lemma2RangeProps
public import Erdos76.Certs.Lemma2.Layers

@[expose] public section

namespace Erdos76.Certs.Lemma2

open Erdos76.CertStream Erdos76.Lemma2Checker

set_option maxRecDepth 200000

kernel_exists_blocks_true lvl_0_s000_ok_c0 :
    (verifyParentChunk18Simd 0 0 1 0 0 layer0 shared0 layer1) :=
  (raw_nat_blocks [raw_nat_block_item [0x2], raw_nat_block_item []])

theorem lvl_0_s000_ok : ParentSeqVerified 0 layer0 shared0 layer1 0 1 0 0 :=
  
  (.leafSimd lvl_0_s000_ok_c0)
end Erdos76.Certs.Lemma2
